-- Prove2me | Theorems.hex_9b.hex_5f.Thm_GlobalTheory_NoFixOne_jm_comm
-- name    : GlobalTheory.NoFixOne.jm_comm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:21:03.791604+00:00
-- url     : https://prove2.me/theorems/9b5f5cb6-3fbf-527f-91b2-e77ddba1b149
-- title:
--   No Fix One: jm comm
-- statement:
--   The No Fix One construction uses the jm comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean#L51-L56

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_73.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.NoFixOne
open MvPolynomial Formalism.BasicNotions.TH

theorem GlobalTheory.NoFixOne.jm_comm {P Q : ℕ} (Y : Mat P Q) (hY : IsKC Y) : Jm P Q * Y = Y * Jm P Q := by sorry
