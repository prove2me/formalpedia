-- Prove2me | Theorems.hex_4c.hex_70.Thm_KurodaLBA_corollary_1_thm2
-- name    : KurodaLBA.corollary_1_thm2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:04.416239+00:00
-- url     : https://prove2.me/theorems/4c7057f0-2ee0-51b9-aa5e-ebbacf256c21
-- title:
--   Corollary 1 (to Theorem 2): L(M, D, Σ′) and L(M, ω) are context-sensitive (corrected: nonempty strings)
-- statement:
--   For every linear-bounded automaton $M$ over a finite vocabulary, every $D\in\{L,R\}$ and every set $\Sigma'$ of states, the nonempty strings of $L(M,D,\Sigma')$ form a context-sensitive language, and so do the nonempty strings of $L(M,\omega)$.
--
--   Differences from the source:
--   - correction: L(M, D, Σ′), resp. L(M, ω), is a context-sensitive language → the nonempty strings of L(M, D, Σ′), resp. L(M, ω), (L(M, D, Σ′), resp. L(M, ω), \ {[]}) form a context-sensitive language; reason: boundary repair at the empty string I: a context-sensitive rule has ω ≠ I (p. 208), so no context-sensitive language contains I (footnote 1, p. 207), while the marker-model automaton of p. 208 runs on every x ∈ V*, including the empty input ##; counterexample to the printed claim: an automaton that moves right in a final state on every symbol accepts (and has computations ending off the right end on) the empty input. Excluded case: only the empty string itself.
--   - reading: multivalued behavior function μ (p. 209); deterministic = Myhill's function μ : V′ × Σ → V′ × Σ × {−1, 0, 1} (p. 208) → μ a s is a nonempty set of moves; deterministic means μ a s is a singleton; reason: a multivalued function is defined at every argument (Myhill's deterministic μ is total); a computation therefore ends only by leaving the tape, as on p. 209
--   - encoding: boundary symbol # ∉ V, V′ = V ∪ {#}, tape #x#, moves k ∈ {−1, 0, 1} → Option Γ with none = #, tape none :: map some x ++ [none], Dir with toInt ∈ {−1, 0, 1}; leaving the tape = moving to position −1 or |x| + 2; reason: Lean convention; same machines and computations
-- source:
--   Kuroda, Inform. Control 7 (1964), Corollary 1 (to Theorem 2), p. 215

import Mathlib
import Definitions.hex_88.hex_9b.Def_KurodaLBA_IsCSL
import Definitions.hex_1d.hex_43.Def_KurodaLBA_LBA
import Definitions.hex_6d.hex_cd.Def_KurodaLBA_ExitLang

namespace KurodaLBA

/-- Corollary 1 (to Theorem 2) (p. 215), Kuroda, Inform. Control 7 (1964) (corrected: nonempty
strings): for every linear-bounded automaton `M`, the nonempty strings of `L(M, D, Σ')` and of
`L(M, ω)` form context-sensitive languages. -/
theorem corollary_1_thm2 {Γ : Type} [Fintype Γ] (M : LBA Γ) :
    (∀ (D : Side) (Sig : Set M.Q), IsCSL (M.exitLang D Sig \ {[]})) ∧
      IsCSL (M.omegaLang \ {[]}) := by sorry

end KurodaLBA
