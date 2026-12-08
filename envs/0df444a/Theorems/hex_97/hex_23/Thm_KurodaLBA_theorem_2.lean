-- Prove2me | Theorems.hex_97.hex_23.Thm_KurodaLBA_theorem_2
-- name    : KurodaLBA.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:55.19893+00:00
-- url     : https://prove2.me/theorems/9723c7ec-14ce-5dcc-a6a3-c3d4bf1ef1f6
-- title:
--   Theorem 2: L(M, D, Σ′) and L(M, ω) are accepted by linear-bounded automata, deterministic ones if M is deterministic
-- statement:
--   Let $M$ be a linear-bounded automaton over a finite vocabulary $V$. For every $D\in\{L,R\}$ and every set $\Sigma'$ of states of $M$, the language $L(M,D,\Sigma')$ is accepted by some linear-bounded automaton $M'$, and if $M$ is deterministic then $M'$ can be taken deterministic. Likewise $L(M,\omega)$ is accepted by some linear-bounded automaton, deterministic if $M$ is. ($M'$ may have a vocabulary larger than $V$; it accepts exactly the strings of the language.)
--
--   Differences from the source:
--   - encoding: an automaton with vocabulary V ⊇ V₁ accepts L ⊆ V₁* → ∃ finite Γ, injective ι : α → Γ and M over Γ with accepted(M) = {ι(w) | w ∈ L}; reason: the inclusion V₁ ⊆ V is an injection; absolute acceptance (strings over V outside V₁* are not accepted) as defined on p. 209; same instances
--   - reading: multivalued behavior function μ (p. 209); deterministic = Myhill's function μ : V′ × Σ → V′ × Σ × {−1, 0, 1} (p. 208) → μ a s is a nonempty set of moves; deterministic means μ a s is a singleton; reason: a multivalued function is defined at every argument (Myhill's deterministic μ is total); a computation therefore ends only by leaving the tape, as on p. 209
--   - encoding: boundary symbol # ∉ V, V′ = V ∪ {#}, tape #x#, moves k ∈ {−1, 0, 1} → Option Γ with none = #, tape none :: map some x ++ [none], Dir with toInt ∈ {−1, 0, 1}; leaving the tape = moving to position −1 or |x| + 2; reason: Lean convention; same machines and computations
--   - encoding: there exists M′ which accepts L; if M is deterministic, so is M′ → LBAAccepts L ∧ (M deterministic → DLBAAccepts L), for each of the four languages; reason: same content: for nondeterministic M the second conjunct is vacuous, for deterministic M a deterministic M′ is in particular an automaton accepting L
-- source:
--   Kuroda, Inform. Control 7 (1964), Theorem 2, p. 214

import Mathlib
import Definitions.hex_1d.hex_43.Def_KurodaLBA_LBA
import Definitions.hex_6d.hex_cd.Def_KurodaLBA_ExitLang
import Definitions.hex_b0.hex_d4.Def_KurodaLBA_Acceptance

namespace KurodaLBA

/-- Theorem 2 (p. 214), Kuroda, Inform. Control 7 (1964): for every linear-bounded automaton `M`,
each of the languages `L(M, D, Σ')` (`D ∈ {L, R}`, `Σ'` any set of states) and `L(M, ω)` is
accepted by some linear-bounded automaton `M'`; if `M` is deterministic, `M'` can be taken
deterministic. -/
theorem theorem_2 {Γ : Type} [Fintype Γ] (M : LBA Γ) :
    (∀ (D : Side) (Sig : Set M.Q),
      LBAAccepts (M.exitLang D Sig) ∧ (M.Deterministic → DLBAAccepts (M.exitLang D Sig))) ∧
    LBAAccepts M.omegaLang ∧ (M.Deterministic → DLBAAccepts M.omegaLang) := by sorry

end KurodaLBA
