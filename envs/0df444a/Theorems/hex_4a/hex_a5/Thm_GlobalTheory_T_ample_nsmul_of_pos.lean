-- Prove2me | Theorems.hex_4a.hex_a5.Thm_GlobalTheory_T_ample_nsmul_of_pos
-- name    : GlobalTheory.T.ample_nsmul_of_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:22:48.310161+00:00
-- url     : https://prove2.me/theorems/4aa5471c-2ab3-51ab-8f3a-0dd7c2feee32
-- title:
--   T: ample nsmul of pos
-- statement:
--   The T construction uses the ample nsmul of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AmpleNsmulStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AmpleNsmulStatement.lean#L7-L8

import Mathlib
import Definitions.hex_81.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmpleNsmul
import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_e9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmpleNsmulStatement
import Theorems.hex_77.hex_02.Thm_GlobalTheory_SS_AmpCub_ample
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ProjVar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ample_nsmul_of_pos : ∀ (F : Type) [Field F] (Y : Var F) (Δ : Y.Dv) (n : ℕ), 0 < n → Y.ample Δ → Y.ample (n • Δ) := by sorry
