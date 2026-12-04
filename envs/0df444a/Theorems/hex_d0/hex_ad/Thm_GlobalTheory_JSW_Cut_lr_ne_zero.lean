-- Prove2me | Theorems.hex_d0.hex_ad.Thm_GlobalTheory_JSW_Cut_lr_ne_zero
-- name    : GlobalTheory.JSW.Cut.lr_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:09:29.667929+00:00
-- url     : https://prove2.me/theorems/d0ad063d-d886-52a9-b6df-c37e4bd29c54
-- title:
--   Cut: lr ne zero
-- statement:
--   The Cut construction uses the lr ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqvCorMulCol.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqvCorMulCol.lean#L29-L33

import Mathlib
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
import Definitions.hex_1c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteCharacterSumEqLocallyConstantOnCompaStatement
import Definitions.hex_57.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactCharAnnihilatorOfMemNhdsZero
import Definitions.hex_d5.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenRowVectorOrbitCompactOpenGLStatement
import Definitions.hex_08.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqvCorMulCol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology GlobalTheory.SmGL GlobalTheory.Whittaker
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.Cut
open GlobalTheory.JSW.KirFin

theorem GlobalTheory.JSW.Cut.lr_ne_zero {F : Type} [NormedField F] {m : ℕ} (h : GL (Fin (m + 1)) F) : lr h ≠ 0 := by sorry
