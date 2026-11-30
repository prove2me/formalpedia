-- Prove2me | Theorems.hex_a4.hex_d8.Thm_PI_UnitaryGroupMassFormula_CntFormula_coord_of_basis
-- name    : PI.UnitaryGroupMassFormula.CntFormula.coord_of_basis
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:58:03.36714+00:00
-- url     : https://prove2.me/theorems/a4d8e423-98cc-5edb-b0d9-e003c9b8badf
-- title:
--   Cnt Formula: coord of basis
-- statement:
--   The Cnt Formula construction uses the coord of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DoubleSumEqDotProduct.lean#L87-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DoubleSumEqDotProduct.lean#L87-L264

import Mathlib
import Definitions.hex_23.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGSC
import Definitions.hex_c9.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DoubleSumEqDotProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open Formalism.MainNotions.S ValuativeRel Matrix
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]

theorem PI.UnitaryGroupMassFormula.CntFormula.coord_of_basis (M : Loc.Model F E) (hl : IsNonarchimedeanLocalField F)
    (e : E ≃ₐ[F] F × F) (he : ∀ x, e (M.L.cj x) = (e x).swap)
    (V : Type) [AddCommGroup V] [Module E V] (H : Loc.HermSp M V) (Λ : Submodule M.L.O V)
    (hΛ : H.IsSelfDual Λ) {n : ℕ} (β : Module.Basis (Fin n) E V) :
    ∃ (π : V ≃+ (Fin n → F) × (Fin n → F)) (Ph : Matrix (Fin n) (Fin n) 𝒪[F]), IsSplitCoord e H Λ π Ph := by sorry
