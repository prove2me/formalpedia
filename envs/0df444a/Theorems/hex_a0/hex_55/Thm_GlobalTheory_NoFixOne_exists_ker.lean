-- Prove2me | Theorems.hex_a0.hex_55.Thm_GlobalTheory_NoFixOne_exists_ker
-- name    : GlobalTheory.NoFixOne.exists_ker
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:20:37.228755+00:00
-- url     : https://prove2.me/theorems/a055febe-1fb7-54ce-a86f-caba819b793a
-- title:
--   No Fix One: exists ker
-- statement:
--   The No Fix One construction uses the exists ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean#L239-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean#L239-L247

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
variable {P Q R S : ℕ}

theorem GlobalTheory.NoFixOne.exists_ker (hSQ : S < Q) (Z : Fin Q → Fin S → ℂ) :
    ∃ v : Fin Q → ℂ, v ≠ 0 ∧ ∀ x, ∑ a, v a * Z a x = 0 := by sorry
