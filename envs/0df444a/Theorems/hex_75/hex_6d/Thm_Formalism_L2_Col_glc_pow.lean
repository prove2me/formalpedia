-- Prove2me | Theorems.hex_75.hex_6d.Thm_Formalism_L2_Col_glc_pow
-- name    : Formalism.L2.Col.glc_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:15:46.928834+00:00
-- url     : https://prove2.me/theorems/756d7b3e-71fd-5c4b-8215-d14486518253
-- title:
--   Col: glc pow
-- statement:
--   The Col construction uses the glc pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlChi.lean#L61-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlChi.lean#L61-L91

import Definitions.hex_ff.hex_4d.Def_Formalism_LocalToGlobal_Columns_TiedGl
import Definitions.hex_b0.hex_50.Def_Formalism_LocalToGlobal_HermitianForms_DefsChi
import Definitions.hex_5a.hex_21.Def_Formalism_LocalToGlobal_Columns_TiedGlChi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.UG Formalism.L2.DIV
open Formalism.L2.Forms (kv)
variable {X : Fields} {Pr : Primes X} {hc : Formalism.BasicNotions.CMData X.F X.E} (hPr : Pr.Ok) (S : GSplit (Pr := Pr) hc) {m : ℕ}
  (Ch : Chars X Pr m) (σ₀ : X.K →+* ℂ) (hCh : Ch.Ok)

theorem Formalism.L2.Col.glc_pow (i : Fin 2) : ∃ om : MulChar (ZMod (Pr.g i)) ℂ, orderOf om = Pr.g i - 1 ∧
    ∀ v h a (n : ℤ), a < m → (tieGLoc hPr S Ch σ₀ hCh).chiB i v h a (n : kv X.F v) = (om ^ (2 * (a + 1))) (n : ZMod (Pr.g i)) := by sorry
