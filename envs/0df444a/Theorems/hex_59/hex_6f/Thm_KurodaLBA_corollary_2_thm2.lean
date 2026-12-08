-- Prove2me | Theorems.hex_59.hex_6f.Thm_KurodaLBA_corollary_2_thm2
-- name    : KurodaLBA.corollary_2_thm2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:53.387537+00:00
-- url     : https://prove2.me/theorems/596fd23f-321e-5772-985f-4513775b9231
-- title:
--   Corollary 2 (to Theorem 2): the language rejected by a linear-bounded automaton is context-sensitive (corrected: nonempty strings)
-- statement:
--   For every linear-bounded automaton $M$ over a finite vocabulary, the nonempty strings rejected by $M$ form a context-sensitive language.
--
--   Differences from the source:
--   - correction: the language rejected by M is a context-sensitive language → the nonempty strings of the language rejected by M (the language rejected by M \ {[]}) form a context-sensitive language; reason: boundary repair at the empty string I: a context-sensitive rule has ω ≠ I (p. 208), so no context-sensitive language contains I (footnote 1, p. 207), while the marker-model automaton of p. 208 runs on every x ∈ V*, including the empty input ##; counterexample to the printed claim: an automaton that moves right in a final state on every symbol accepts (and has computations ending off the right end on) the empty input. Excluded case: only the empty string itself.
--   - reading: multivalued behavior function μ (p. 209); deterministic = Myhill's function μ : V′ × Σ → V′ × Σ × {−1, 0, 1} (p. 208) → μ a s is a nonempty set of moves; deterministic means μ a s is a singleton; reason: a multivalued function is defined at every argument (Myhill's deterministic μ is total); a computation therefore ends only by leaving the tape, as on p. 209
--   - encoding: boundary symbol # ∉ V, V′ = V ∪ {#}, tape #x#, moves k ∈ {−1, 0, 1} → Option Γ with none = #, tape none :: map some x ++ [none], Dir with toInt ∈ {−1, 0, 1}; leaving the tape = moving to position −1 or |x| + 2; reason: Lean convention; same machines and computations
-- source:
--   Kuroda, Inform. Control 7 (1964), Corollary 2 (to Theorem 2), p. 219

import Mathlib
import Definitions.hex_88.hex_9b.Def_KurodaLBA_IsCSL
import Definitions.hex_1d.hex_43.Def_KurodaLBA_LBA

namespace KurodaLBA

/-- Corollary 2 (to Theorem 2) (p. 219), Kuroda, Inform. Control 7 (1964) (corrected: nonempty
strings): the nonempty strings rejected by a linear-bounded automaton form a context-sensitive
language. -/
theorem corollary_2_thm2 {Γ : Type} [Fintype Γ] (M : LBA Γ) :
    IsCSL (M.rejected \ {[]}) := by sorry

end KurodaLBA
