-- Prove2me | Theorems.hex_5f.hex_e5.Thm_P2M_GlobalTheory_T_range_rigOfOmega_le_range_rigExtMap_verschiebung__7a512f75e268
-- name    : P2M_GlobalTheory_T_range_rigOfOmega_le_range_rigExtMap_verschiebung__7a512f75e268
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T01:54:17.577765+00:00
-- url     : https://prove2.me/theorems/5fe52d5c-3412-50ec-ad5f-a3fcaf5df9fe
-- title:
--   P2 M Global Theory T range rig Of Omega le range rig Ext Map verschiebung  7a512f75e268: P2 M Global Theory T range rig Of Omega le range rig Ext Map verschiebung  7a512f75e268
-- statement:
--   The P2 M Global Theory T range rig Of Omega le range rig Ext Map verschiebung  7a512f75e268 construction uses the P2 M Global Theory T range rig Of Omega le range rig Ext Map verschiebung  7a512f75e268 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RangeRigOfOmegaLeRangeRigExtMapVerschiebungStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RangeRigOfOmegaLeRangeRigExtMapVerschiebungStatement.lean#L9-L10

import Mathlib
import Definitions.hex_c3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeRigOfOmegaLeRangeRigExtMapVerschiebung
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_71.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeRigOfOmegaLeRangeRigExtMapVerschiebungStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_range_rigOfOmega_le_range_rigExtMap_verschiebung__7a512f75e268 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (h : (p : K) = 0) (G : PDivGroup p K), LinearMap.range (frobTwist h G).rigOfOmega ≤ LinearMap.range (rigExtMap (verschiebung h G)) := by sorry

alias «GlobalTheory».«T».«range_rigOfOmega_le_range_rigExtMap_verschiebung'» := P2M_GlobalTheory_T_range_rigOfOmega_le_range_rigExtMap_verschiebung__7a512f75e268
