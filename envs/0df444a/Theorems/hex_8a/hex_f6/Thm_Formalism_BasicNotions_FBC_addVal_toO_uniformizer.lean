-- Prove2me | Theorems.hex_8a.hex_f6.Thm_Formalism_BasicNotions_FBC_addVal_toO_uniformizer
-- name    : Formalism.BasicNotions.FBC.addVal_toO_uniformizer
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:24:42.451181+00:00
-- url     : https://prove2.me/theorems/8af6b73c-bf06-5f0d-97bb-28342ff15c73
-- title:
--   FBC: add Val to O uniformizer
-- statement:
--   The FBC construction uses the add Val to O uniformizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L859-L896
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L859-L896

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

theorem Formalism.BasicNotions.FBC.addVal_toO_uniformizer (hsurj : ∀ c : O, ∃ x : K, σ x = algebraMap O Kf c) (ϖ : A)
    (hϖ : w.intValuation ϖ = WithZero.exp (-1 : ℤ)) : addVal O (toO w σ hσ ϖ) = 1 := by sorry
