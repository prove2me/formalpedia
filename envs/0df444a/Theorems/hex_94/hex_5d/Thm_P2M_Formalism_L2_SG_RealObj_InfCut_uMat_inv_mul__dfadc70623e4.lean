-- Prove2me | Theorems.hex_94.hex_5d.Thm_P2M_Formalism_L2_SG_RealObj_InfCut_uMat_inv_mul__dfadc70623e4
-- name    : P2M_Formalism_L2_SG_RealObj_InfCut_uMat_inv_mul__dfadc70623e4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:02:24.731318+00:00
-- url     : https://prove2.me/theorems/945d24db-0bff-517a-8f85-c64d700a6dbb
-- title:
--   P2 M Formalism L2 SG Real Obj Inf Cut u Mat inv mul  dfadc70623e4: P2 M Formalism L2 SG Real Obj Inf Cut u Mat inv mul  dfadc70623e4
-- statement:
--   The P2 M Formalism L2 SG Real Obj Inf Cut u Mat inv mul  dfadc70623e4 construction uses the P2 M Formalism L2 SG Real Obj Inf Cut u Mat inv mul  dfadc70623e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/InfCut.lean#L170-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/InfCut.lean#L170-L171

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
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
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.HidaSetting

theorem P2M_Formalism_L2_SG_RealObj_InfCut_uMat_inv_mul__dfadc70623e4 {n : ℕ} {ε : Fin n → Bool} (a : Formalism.REAL.UJ ε) : uMat a⁻¹ * uMat a = 1 := by sorry

alias «Formalism».«L2».«SG».«RealObj».«InfCut».«uMat_inv_mul'» := P2M_Formalism_L2_SG_RealObj_InfCut_uMat_inv_mul__dfadc70623e4
