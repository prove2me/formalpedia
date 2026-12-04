-- Prove2me | Theorems.hex_b5.hex_b0.Thm_Formalism_L2_SG_NGCut_CorankRelation_Th_symm
-- name    : Formalism.L2.SG.NGCut.CorankRelation.Th_symm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:17:24.175512+00:00
-- url     : https://prove2.me/theorems/b5b060e0-51b1-589c-bb5b-d604321940d0
-- title:
--   Corank Relation: Th symm
-- statement:
--   The Corank Relation construction uses the Th symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CorankRelation.lean#L139-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CorankRelation.lean#L139-L184

import Mathlib
import Definitions.hex_e1.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepHeightOfNormOne
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_25.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_DensInertDisplayHolds
import Definitions.hex_ce.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_FinrankOrthAddLe
import Definitions.hex_a8.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CorankRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.CorankRelation
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem Formalism.L2.SG.NGCut.CorankRelation.Th_symm {T T' : E} (k : ℕ) (hdim : finrank E S.V = k + 2 * r + 1) (Λ : Submodule (𝓞 E) S.V)
    (hΛ : Submodule.IsLattice E Λ) (F : LFlag S r T) (F₁ F₂ : LFlag S r T') (β : S.V ≃ₗ[E] S.V)
    (hL : IsLift Λ F) (hL₁ : IsLift Λ F₁) (hL₂ : IsLift Λ F₂) (hG₁ : Gval F F₁ ≠ 0) (hG₂ : Gval F F₂ ≠ 0)
    (hβ : ∀ x, x ∈ Xsp F₁ ↔ β x ∈ Xsp F₂) (h : Th Λ F F₁ F₂ β = Hp Λ F F₁) :
    Th Λ F F₂ F₁ β⁻¹ = Hp Λ F F₂ := by sorry
