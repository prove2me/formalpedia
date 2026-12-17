-- Prove2me | Theorems.hex_4a.hex_a4.Thm_GlobalTheory_WholeFlag_Glue_fullFrame_leftInv_map
-- name    : GlobalTheory.WholeFlag.Glue.fullFrame_leftInv_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:23:31.99048+00:00
-- url     : https://prove2.me/theorems/4aa4cb26-e329-53b0-a27a-24a49d01038a
-- title:
--   Glue: full Frame left Inv map
-- statement:
--   The Glue construction uses the full Frame left Inv map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullFrameLeftInvMap.lean#L46-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullFrameLeftInvMap.lean#L46-L56

import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameLeftInvMap
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue
open scoped Matrix
set_option autoImplicit false
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue

theorem GlobalTheory.WholeFlag.Glue.fullFrame_leftInv_map : ∀ {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {g : ℕ}
    (U : Matrix (Fin (g + g)) (Fin g) R) (J : Matrix (Fin (g + g)) (Fin (g + g)) R) (τ : Fin g → Fin (g + g)),
    IsUnit J.det → IsUnit (rowSel τ * U : Matrix (Fin g) (Fin g) R).det →
    (fullFrame U J (leftInv U τ)).map f = fullFrame (U.map f) (J.map f) (leftInv (U.map f) τ) := by sorry
