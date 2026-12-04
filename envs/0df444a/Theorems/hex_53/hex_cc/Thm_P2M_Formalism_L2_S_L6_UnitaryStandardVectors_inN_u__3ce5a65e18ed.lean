-- Prove2me | Theorems.hex_53.hex_cc.Thm_P2M_Formalism_L2_S_L6_UnitaryStandardVectors_inN_u__3ce5a65e18ed
-- name    : P2M_Formalism_L2_S_L6_UnitaryStandardVectors_inN_u__3ce5a65e18ed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:14:59.55163+00:00
-- url     : https://prove2.me/theorems/53cca5d6-3a95-5e2f-91e1-15fd6d53562d
-- title:
--   P2 M Formalism L2 S L6 Unitary Standard Vectors in N u  3ce5a65e18ed: P2 M Formalism L2 S L6 Unitary Standard Vectors in N u  3ce5a65e18ed
-- statement:
--   The P2 M Formalism L2 S L6 Unitary Standard Vectors in N u  3ce5a65e18ed construction uses the P2 M Formalism L2 S L6 Unitary Standard Vectors in N u  3ce5a65e18ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/UMatMulInv.lean#L64-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/UMatMulInv.lean#L64-L84

import Mathlib
import Definitions.hex_93.hex_0f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SubOneMulVec
import Definitions.hex_9c.hex_15.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_UMatMulInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Matrix Topology
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.L6 Formalism.L2.S.L6.UnitaryStandardVectors
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.Carrier.JointQuot
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (w : Point D.host.E (D.R.rS + 1))
  (v : InfinitePlace X.B.I.F)
variable (hw : OkPt X u u' w)
include hw

theorem P2M_Formalism_L2_S_L6_UnitaryStandardVectors_inN_u__3ce5a65e18ed (c : FreeE w → ℂ) :
    InN (X.B.I.ε v) (fun a => rv X.B.I v (X.eR a)) (rv X.B.I v (X.zR u'))
      (uMat ((gamW X u u' w v)⁻¹ * yU X u u' w v c hw * gamW X u u' w v)) := by sorry

alias «Formalism».«L2».«S».«L6».«UnitaryStandardVectors».«inN_u'» := P2M_Formalism_L2_S_L6_UnitaryStandardVectors_inN_u__3ce5a65e18ed
