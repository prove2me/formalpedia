-- Prove2me | Theorems.hex_bb.hex_cf.Thm_Formalism_BasicNotions_FBC_flat_ext
-- name    : Formalism.BasicNotions.FBC.flat_ext
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:18:37.939372+00:00
-- url     : https://prove2.me/theorems/bbcf3993-f045-5239-9658-6cf15e145d0f
-- title:
--   FBC: flat ext
-- statement:
--   The FBC construction uses the flat ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L642-L731
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L642-L731

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.FBC
open TensorProduct IsLocalRing
open IsDedekindDomain IsDiscreteValuationRing
variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (w : HeightOneSpectrum A)
  {O Kf : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [IsFractionRing O Kf]
  (σ : K →+* Kf) (hσ : ∀ x : K, w.valuation K x ≤ 1 ↔ σ x ∈ Set.range (algebraMap O Kf))

theorem Formalism.BasicNotions.FBC.flat_ext {V W ι : Type*} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
    [AddCommGroup W] [Module Kf W] [Module O W] [IsScalarTower O Kf W]
    (φ : V →+ W) (hφ : ∀ (a : K) x, φ (a • x) = σ a • φ x) (b : Basis ι K V)
    (hb : LinearIndependent Kf (φ ∘ b)) :
    (∀ (N M : Submodule A V), N ≤ M → ∀ (x : A) (r : ℕ),
      w.valuation K (algebraMap A K x) = WithZero.exp (-(r : ℤ)) →
    Module.length O (↥(Submodule.span O (φ '' (M : Set V))) ⧸
        (Submodule.span O (φ '' (N : Set V))).comap (Submodule.span O (φ '' (M : Set V))).subtype) * r =
      (letI : w.asIdeal.IsPrime := w.isPrime
       Module.length (Localization.AtPrime w.asIdeal)
        (LocalizedModule w.asIdeal.primeCompl (↥M ⧸ N.comap M.subtype))) * addVal O (toO w σ hσ x)) ∧
    (∀ (L : Submodule A V) (U : Submodule K V),
      Submodule.span O (φ '' (L : Set V)) ⊓ (Submodule.span Kf (φ '' (U : Set V))).restrictScalars O =
        Submodule.span O (φ '' ((L ⊓ U.restrictScalars A : Submodule A V) : Set V))) := by sorry
