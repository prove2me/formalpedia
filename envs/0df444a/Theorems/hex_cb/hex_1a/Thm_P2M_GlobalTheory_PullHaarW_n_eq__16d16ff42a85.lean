-- Prove2me | Theorems.hex_cb.hex_1a.Thm_P2M_GlobalTheory_PullHaarW_n_eq__16d16ff42a85
-- name    : P2M_GlobalTheory_PullHaarW_n_eq__16d16ff42a85
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:38:04.344017+00:00
-- url     : https://prove2.me/theorems/cb1afb76-bad1-54c1-b6a7-902c600b2073
-- title:
--   P2 M Global Theory Pull Haar W n eq  16d16ff42a85: P2 M Global Theory Pull Haar W n eq  16d16ff42a85
-- statement:
--   The P2 M Global Theory Pull Haar W n eq  16d16ff42a85 construction uses the P2 M Global Theory Pull Haar W n eq  16d16ff42a85 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarMeasureBesselUnitaryEqPullbackProduct.lean#L124-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarMeasureBesselUnitaryEqPullbackProduct.lean#L124-L125

import Mathlib
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ConstC
import Definitions.hex_6d.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NinfGClosed
import Definitions.hex_ce.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BaseOfCore
import Definitions.hex_94.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarMeasureBesselUnitaryEqPullbackProduct
import Theorems.hex_26.hex_1c.Thm_P2M_Formalism_L2_SG_Pf_Choice_n_eq__f352f3dbb958

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PullHaarW
open Formalism.L2.SG.RealObj
open Formalism.L2.SG.RealObj.InfCut.ProductExactness
variable {D : D7} {X : HidaSetting D}

theorem P2M_GlobalTheory_PullHaarW_n_eq__16d16ff42a85 : X.B.I.n = 2 * D.R.rS + D.R.k + 1 := by sorry

alias «GlobalTheory».«PullHaarW».«n_eq'» := P2M_GlobalTheory_PullHaarW_n_eq__16d16ff42a85
