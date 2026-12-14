-- Prove2me | Theorems.hex_d9.hex_34.Thm_P2M_GlobalTheory_T_posSemidef_det_le_prod_diag__67146fd2a554
-- name    : P2M_GlobalTheory_T_posSemidef_det_le_prod_diag__67146fd2a554
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T14:46:28.428593+00:00
-- url     : https://prove2.me/theorems/d9342199-c630-5546-958a-f12fe2b1ae3e
-- title:
--   P2 M Global Theory T pos Semidef det le prod diag  67146fd2a554: P2 M Global Theory T pos Semidef det le prod diag  67146fd2a554
-- statement:
--   The P2 M Global Theory T pos Semidef det le prod diag  67146fd2a554 construction uses the P2 M Global Theory T pos Semidef det le prod diag  67146fd2a554 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PosSemidefRealDetLeProdDiagStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PosSemidefRealDetLeProdDiagStatement.lean#L6-L7

import Mathlib
import Definitions.hex_81.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosSemidefRealDetLeProdDiag
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_1d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosSemidefRealDetLeProdDiagStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_posSemidef_det_le_prod_diag__67146fd2a554 : ∀ (m : ℕ) (G : Matrix (Fin m) (Fin m) ℝ), G.PosSemidef → G.det ≤ ∏ i, G i i := by sorry

alias «GlobalTheory».«T».«posSemidef_det_le_prod_diag'» := P2M_GlobalTheory_T_posSemidef_det_le_prod_diag__67146fd2a554
