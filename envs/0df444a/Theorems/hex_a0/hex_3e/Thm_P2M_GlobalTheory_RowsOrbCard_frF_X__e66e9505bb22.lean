-- Prove2me | Theorems.hex_a0.hex_3e.Thm_P2M_GlobalTheory_RowsOrbCard_frF_X__e66e9505bb22
-- name    : P2M_GlobalTheory_RowsOrbCard_frF_X__e66e9505bb22
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:47:11.674242+00:00
-- url     : https://prove2.me/theorems/a03ed35b-bb9c-5c91-9ff6-ad57991a15c3
-- title:
--   P2 M Global Theory Rows Orb Card fr F X  e66e9505bb22: P2 M Global Theory Rows Orb Card fr F X  e66e9505bb22
-- statement:
--   The P2 M Global Theory Rows Orb Card fr F X  e66e9505bb22 construction uses the P2 M Global Theory Rows Orb Card fr F X  e66e9505bb22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardRowAutomorphismsEqLatticeStabilizer.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardRowAutomorphismsEqLatticeStabilizer.lean#L24-L29

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_24.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabilizerSymmMapsOrthogonal
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_56.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardRowAutomorphismsEqLatticeStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowsOrbCard
open GlobalTheory.RowsOrb
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}

theorem P2M_GlobalTheory_RowsOrbCard_frF_X__e66e9505bb22 (F : FlagG S r T) (hT : T ≠ 0) : (GlobalTheory.TypeAsm.frF F hT).X = F.X := by sorry

alias «GlobalTheory».«RowsOrbCard».«frF_X'» := P2M_GlobalTheory_RowsOrbCard_frF_X__e66e9505bb22
