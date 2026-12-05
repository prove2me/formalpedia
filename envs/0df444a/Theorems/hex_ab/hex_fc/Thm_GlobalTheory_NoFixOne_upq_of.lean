-- Prove2me | Theorems.hex_ab.hex_fc.Thm_GlobalTheory_NoFixOne_upq_of
-- name    : GlobalTheory.NoFixOne.upq_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:34:19.185494+00:00
-- url     : https://prove2.me/theorems/abfcd598-7421-5fed-8d1b-ee6af2999e18
-- title:
--   No Fix One: upq of
-- statement:
--   The No Fix One construction uses the upq of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean#L58-L60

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

theorem GlobalTheory.NoFixOne.upq_of {P Q : ℕ} (A : Mat P Q) (hA : IsKC A) (hs : Aᴴ = -A) : A ∈ upq P Q := by sorry
