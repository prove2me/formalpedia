-- Prove2me | Theorems.hex_a6.hex_bc.Thm_P2M_Formalism_L2_SG_RealObj_FlagExtensionRegularity_uMat_mul_inv__e5102ce43ace
-- name    : P2M_Formalism_L2_SG_RealObj_FlagExtensionRegularity_uMat_mul_inv__e5102ce43ace
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:48:53.5271+00:00
-- url     : https://prove2.me/theorems/a6bcdda5-f502-534e-9dd6-7e46bba32342
-- title:
--   P2 M Formalism L2 SG Real Obj Flag Extension Regularity u Mat mul inv  e5102ce43ace: P2 M Formalism L2 SG Real Obj Flag Extension Regularity u Mat mul inv  e5102ce43ace
-- statement:
--   The P2 M Formalism L2 SG Real Obj Flag Extension Regularity u Mat mul inv  e5102ce43ace construction uses the P2 M Formalism L2 SG Real Obj Flag Extension Regularity u Mat mul inv  e5102ce43ace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/FlagExtensionRegularity.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/FlagExtensionRegularity.lean#L48-L49

import Mathlib
import Definitions.hex_75.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianBlockSpans
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_e5.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FlagExtensionRegularity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ComplexConjugate
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.FlagExtensionRegularity
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.RealObj.HermitianBlockSpans Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem P2M_Formalism_L2_SG_RealObj_FlagExtensionRegularity_uMat_mul_inv__e5102ce43ace {n : ℕ} {ε : Fin n → Bool} (a : Formalism.REAL.UJ ε) : uMat a * uMat a⁻¹ = 1 := by sorry

alias «Formalism».«L2».«SG».«RealObj».«FlagExtensionRegularity».«uMat_mul_inv'» := P2M_Formalism_L2_SG_RealObj_FlagExtensionRegularity_uMat_mul_inv__e5102ce43ace
