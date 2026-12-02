-- Prove2me | Theorems.hex_97.hex_e4.Thm_UpperTheory_Lit_Bur_KShift_kType_of_highest
-- name    : UpperTheory.Lit.Bur.KShift.kType_of_highest
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:39:02.041325+00:00
-- url     : https://prove2.me/theorems/97e48067-11e5-5d10-b1ea-4e85007c3ed4
-- title:
--   KShift: k Type of highest
-- statement:
--   The KShift construction uses the k Type of highest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/KShift.lean#L223-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/KShift.lean#L223-L250

import Mathlib
import Definitions.hex_17.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_NsqEqRnSq
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_c8.hex_0c.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinalAll
import Definitions.hex_08.hex_2e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_WeightsCompactStabilizer
import Definitions.hex_63.hex_1a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_KShift
import Theorems.hex_9a.hex_76.Thm_CompanionTheory_D_DSIC_hHWofType
import Theorems.hex_b7.hex_15.Thm_CompanionTheory_D_DSIC_hLowSpan
import Theorems.hex_61.hex_75.Thm_CompanionTheory_D_DSIC_hSmMod
import Theorems.hex_7b.hex_69.Thm_CompanionTheory_D_DSIC_hStabLink
import Theorems.hex_d4.hex_c8.Thm_CompanionTheory_D_DSIC_hWtLink
import Theorems.hex_49.hex_81.Thm_CompanionTheory_D_gk_HwAlg_word_cons
import Theorems.hex_db.hex_2f.Thm_CompanionTheory_D_gk_HwAlg_word_nil
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_cons
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_nil
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil


set_option autoImplicit false
open scoped InnerProductSpace
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight)
open CompanionTheory.D.DSIC (KRel KUnit KStab)
open CompanionTheory.D.gk.HwAlg (word word_nil word_cons)
open GlobalTheory.CompanionTheory.KLowSpan (kLowSpan KLower)
open PI.UpqRep (root)
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.KShift
variable {n : ℕ} {ε : Fin n → Bool}
open CompanionTheory.D.DSIC (IsSmMod hStabLink hWtLink hLowSpan hHWofType hSmMod)
open PI.UpqRep (IsKTypeOf IsKStableOn IsURepOn UJset)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {Sm : Submodule ℂ H}
  {E : Fin n → Fin n → Module.End ℂ Sm}

theorem UpperTheory.Lit.Bur.KShift.kType_of_highest (hσ : IsURepOn (UJset ε) σ) (hM : IsSmMod ε σ Sm E) {μ : Fin n → ℝ}
    {x : Sm} (hx0 : x ≠ 0) (hhw : KHighest ε E μ x) {Q : Submodule ℂ Sm}
    (hQf : FiniteDimensional ℂ Q) (hQ : KStab ε E Q) (hxQ : x ∈ Q) :
    ∃ L : Submodule ℂ Sm, x ∈ L ∧ IsKTypeOf ε σ μ (L.map Sm.subtype) := by sorry
