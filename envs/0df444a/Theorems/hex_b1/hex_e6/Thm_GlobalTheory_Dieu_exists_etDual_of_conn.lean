-- Prove2me | Theorems.hex_b1.hex_e6.Thm_GlobalTheory_Dieu_exists_etDual_of_conn
-- name    : GlobalTheory.Dieu.exists_etDual_of_conn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T03:28:39.992309+00:00
-- url     : https://prove2.me/theorems/b1e64423-3c83-5ae1-aa5d-90321b299055
-- title:
--   Dieu: exists et Dual of conn
-- statement:
--   The Dieu construction uses the exists et Dual of conn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtDualOfConn.lean#L129-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtDualOfConn.lean#L129-L136

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_6e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRedDual
import Definitions.hex_81.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupBaseChangeIsConnIsEtPerfectStatement
import Definitions.hex_90.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDieudonneTransposeSemilinearHomDualGroupsStatement
import Definitions.hex_5c.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDieudonneTransposeOfHomEqCompDualHomStatement
import Definitions.hex_1b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDieudonneTransposeCompStatement
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDieudonneTransposeEqRigidifiedExtensionPullStatement
import Definitions.hex_16.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDieudonneTransposeAbsFrobeniusApplyFStatement
import Definitions.hex_11.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtDualOfConn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.Dieu.EtFromConn
open GlobalTheory GlobalTheory.Dieu

theorem GlobalTheory.Dieu.exists_etDual_of_conn : ∀ (p : ℕ) [Fact p.Prime] (B : Base p (fun _ _ G => G.IsConn)),
    ∃ C : Base p (fun _ _ G => G.IsEt), C.EtDual B := by sorry
