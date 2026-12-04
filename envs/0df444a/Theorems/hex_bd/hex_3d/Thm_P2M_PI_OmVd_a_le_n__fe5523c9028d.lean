-- Prove2me | Theorems.hex_bd.hex_3d.Thm_P2M_PI_OmVd_a_le_n__fe5523c9028d
-- name    : P2M_PI_OmVd_a_le_n__fe5523c9028d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:36.270273+00:00
-- url     : https://prove2.me/theorems/bd3da18c-bae5-53d2-97ef-97cc18742b0d
-- title:
--   P2 M PI Om Vd a le n  fe5523c9028d: P2 M PI Om Vd a le n  fe5523c9028d
-- statement:
--   The P2 M PI Om Vd a le n  fe5523c9028d construction uses the P2 M PI Om Vd a le n  fe5523c9028d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/OmVBadTOf.lean#L91-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/OmVBadTOf.lean#L91-L95

import Mathlib
import Definitions.hex_82.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_LocalGramMatrixFrame
import Definitions.hex_26.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OmAtComplZero
import Definitions.hex_c4.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_UnifExHolds
import Definitions.hex_a9.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVBadTOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmVd
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory PI.OmLocU
open scoped TensorProduct
open Formalism.L2.SG.Pf.NcVal.OmVSt Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.TypedSets
variable {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)

theorem P2M_PI_OmVd_a_le_n__fe5523c9028d : D.R.rS + 1 + D.R.rS ≤ X.B.I.n := by sorry

alias «PI».«OmVd».«a_le_n'» := P2M_PI_OmVd_a_le_n__fe5523c9028d
