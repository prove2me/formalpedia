-- Prove2me | Theorems.hex_96.hex_d7.Thm_KurodaLBA_corollary_thm1
-- name    : KurodaLBA.corollary_thm1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:55.195565+00:00
-- url     : https://prove2.me/theorems/96d7c16a-ef06-5e8a-9450-36bb52cecb86
-- title:
--   Corollary (to Theorem 1): the intersection of two context-sensitive languages is context-sensitive
-- statement:
--   If $L_1,L_2\subseteq V_1^*$ are context-sensitive languages over the same finite alphabet $V_1$, then $L_1\cap L_2$ is a context-sensitive language.
--
--   Differences from the source:
--   - encoding: two context-sensitive languages L₁, L₂ (each a set of strings over some finite set) → L₁ L₂ : Language α over one finite alphabet α; reason: a language over V₁ is a language over any finite V ⊇ V₁ with the same context-sensitivity (a grammar with terminals V₁ is one with terminals V), so taking α = V₁ ∪ V₂ covers every pair; same instances
-- source:
--   Kuroda, Inform. Control 7 (1964), Corollary (to Theorem 1), p. 214

import Mathlib
import Definitions.hex_88.hex_9b.Def_KurodaLBA_IsCSL

namespace KurodaLBA

/-- Corollary (to Theorem 1) (p. 214), Kuroda, Inform. Control 7 (1964): the intersection of two
context-sensitive languages is a context-sensitive language. -/
theorem corollary_thm1 {α : Type} [Fintype α] (L₁ L₂ : Language α)
    (h₁ : IsCSL L₁) (h₂ : IsCSL L₂) : IsCSL (L₁ ⊓ L₂) := by sorry

end KurodaLBA
