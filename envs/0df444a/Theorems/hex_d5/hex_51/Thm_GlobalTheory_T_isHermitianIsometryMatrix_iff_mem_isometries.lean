-- Prove2me | Theorems.hex_d5.hex_51.Thm_GlobalTheory_T_isHermitianIsometryMatrix_iff_mem_isometries
-- name    : GlobalTheory.T.isHermitianIsometryMatrix_iff_mem_isometries
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:11:44.310669+00:00
-- url     : https://prove2.me/theorems/d551b465-320e-59b0-8717-697047fe8ec0
-- title:
--   T: is Hermitian Isometry Matrix iff mem isometries
-- statement:
--   The T construction uses the is Hermitian Isometry Matrix iff mem isometries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsHermitianIsometryMatrixIffMemIsometriesStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsHermitianIsometryMatrixIffMemIsometriesStatement.lean#L9-L10

import Mathlib
import Definitions.hex_ea.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHermitianIsometryMatrixIffMemIsometries
import Mathlib
import Definitions.hex_d7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordEquivSymmApply
import Definitions.hex_ec.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHermitianIsometryMatrixIffMemIsometriesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting GlobalTheory.CovDom GlobalTheory.CovDomGrp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isHermitianIsometryMatrix_iff_mem_isometries : ∀ {D : D7} (X : HidaSetting D) (n : (VS D).V ≃ₗ[D.host.E] (VS D).V) (γ : Matrix (Fin (2 * D.R.rS + D.R.k + 1)) (Fin (2 * D.R.rS + D.R.k + 1)) D.host.E), (∀ y, crdH X (n y) = γ *ᵥ crdH X y) → (GlobalTheory.SgAlg.IsUn (D.sp.cm.sig : D.host.E →+* D.host.E) (Jc X) γ ↔ n ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) := by sorry
