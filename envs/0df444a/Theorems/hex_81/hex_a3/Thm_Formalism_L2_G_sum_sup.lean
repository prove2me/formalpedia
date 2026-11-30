-- Prove2me | Theorems.hex_81.hex_a3.Thm_Formalism_L2_G_sum_sup
-- name    : Formalism.L2.G.sum_sup
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:02:45.611425+00:00
-- url     : https://prove2.me/theorems/81a36b40-b7c5-4d9c-b589-6f3a57dd3fd8
-- title:
--   G: sum sup
-- statement:
--   The G construction uses the sum sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/JoinForms.lean#L75-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/JoinForms.lean#L75-L108

import Definitions.hex_0a.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_AtGLev
import Definitions.hex_9c.hex_a7.Def_Formalism_LocalToGlobal_HermitianForms_PsiZeroNontrivialCharacter
import Definitions.hex_5f.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_JoinForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable {k : Type} [Field k] {n : ℕ} {a t : ℕ}

theorem Formalism.L2.G.sum_sup (han : a ≤ n) (skip : ℕ) (Sd : Finset ℕ) (hSd : ∀ x, x + 1 < a → (x ∈ Sd ↔ x + 1 ≠ skip))
    (M : Matrix (Fin n) (Fin n) k) :
    (∑ x : Fin n, ∑ y : Fin n, if (x : ℕ) + 1 = y ∧ (y : ℕ) < a ∧ (y : ℕ) ≠ skip then M x y else 0) =
      ∑ x ∈ Sd.filter (fun x => x + 1 < a), entN M x (x + 1) := by sorry
