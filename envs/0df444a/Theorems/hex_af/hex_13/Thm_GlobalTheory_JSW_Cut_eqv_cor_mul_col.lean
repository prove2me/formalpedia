-- Prove2me | Theorems.hex_af.hex_13.Thm_GlobalTheory_JSW_Cut_eqv_cor_mul_col
-- name    : GlobalTheory.JSW.Cut.eqv_cor_mul_col
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:06:06.561417+00:00
-- url     : https://prove2.me/theorems/af137cda-39de-5746-95ae-5ce0e8faf518
-- title:
--   Cut: eqv cor mul col
-- statement:
--   The Cut construction uses the eqv cor mul col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqvCorMulCol.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqvCorMulCol.lean#L13-L18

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

theorem GlobalTheory.JSW.Cut.eqv_cor_mul_col {F : Type} [NormedField F] {ψ : AddChar F ℂ} {m : ℕ} {W : GL (Fin (m + 2)) F → ℂ}
    (hW : Eqv ψ W) (h : GL (Fin (m + 1)) F) (x : Fin (m + 1) → F) :
    W (cor h * mir 1 x) = ψ (lr h ⬝ᵥ x) * W (cor h) := by sorry
