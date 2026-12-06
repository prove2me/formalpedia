-- Prove2me | Theorems.hex_6c.hex_d1.Thm_GlobalTheory_Mass_RowEx_exists_adapted
-- name    : GlobalTheory.Mass.RowEx.exists_adapted
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:02:38.920718+00:00
-- url     : https://prove2.me/theorems/6cd117b7-878c-5688-aa8b-b714ce587e91
-- title:
--   Row Ex: exists adapted
-- statement:
--   The Row Ex construction uses the exists adapted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUnimodularGe.lean#L152-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUnimodularGe.lean#L152-L252

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CyclicDiscriminantLatticesFormOneGenus
import Definitions.hex_da.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeUnimodular
import Definitions.hex_27.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularGe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.RowEx
open GlobalTheory.Mass.RowPerp
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem GlobalTheory.Mass.RowEx.exists_adapted {h : V →ₗ⋆[K] V →ₗ[K] K} (hs : h.IsSymm) (hn : h.Nondegenerate)
    {M : Submodule (𝓞 K) V} (hM : Submodule.IsLattice K M) (hu : IsUnimodular h M) {r : ℕ} (e f : Fin r → V)
    (I : Fin r → FractionalIdeal (𝓞 K)⁰ K) (hI : ∀ a, (1 : K) ∈ I a) (hee : ∀ a b, h (e a) (e b) = 0)
    (hff : ∀ a b, h (f a) (f b) = 0) (hef : ∀ a b, h (e a) (f b) = if a = b then 1 else 0) (z g : V)
    (hez : ∀ a, h (e a) z = 0) (hfz : ∀ a, h (f a) z = 0) (heg : ∀ a, h (e a) g = 0) (hfg : ∀ a, h (f a) g = 0)
    (hzz : h z z ∈ (1 : Submodule (𝓞 K) K)) (hgg : h g g ∈ (1 : Submodule (𝓞 K) K)) (hgz : h g z = 1) :
    ∃ Λ : Submodule (𝓞 K) V, Submodule.IsLattice K Λ ∧ IsUnimodular h Λ ∧ z ∈ Λ ∧ g ∈ Λ ∧
      Λ ⊓ (Submodule.span K (Set.range e)).restrictScalars (𝓞 K) =
        Submodule.span (𝓞 K) {y | ∃ (a : Fin r) (x : K), x ∈ I a ∧ y = x • e a} := by sorry
