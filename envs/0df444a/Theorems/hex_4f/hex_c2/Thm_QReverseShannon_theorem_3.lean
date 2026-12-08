-- Prove2me | Theorems.hex_4f.hex_c2.Thm_QReverseShannon_theorem_3
-- name    : QReverseShannon.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:48:12.108847+00:00
-- url     : https://prove2.me/theorems/4fc2fae5-8e0b-51f5-8cbd-815338f171a9
-- title:
--   Theorem 3 — Quantum Reverse Shannon Theorem, parts (a)-(e)
-- statement:
--   Let $\mathcal N:A\to B$ be a quantum channel on finite-dimensional systems ($A$ nonempty), given by an isometric extension $U:A\to B\otimes E$, and let $\mathcal N_F$ be the feedback channel that gives $E$ to Alice. Entropic quantities refer to $\Psi^{RBE}=(I_R\otimes U)(\Phi_\rho)$. Then parts (a)-(e) hold as stated in `QReverseShannon.QRST`. (a) $\langle\mathcal N_F:\rho\rangle=\tfrac12I(R;B)_\rho[q\to q]+\tfrac12I(E;B)_\rho[qq]$, and $\langle\mathcal N_F:\rho\rangle\le q[q\to q]+e[qq]$ iff $q\ge\max\{\tfrac12I(R;B),H(B)-e\}$. (b) The tradeoff characterization (19)-(22) and the cost formula (23) for non-feedback simulation on $\rho^{\otimes n}$. (c) Without entanglement, $\langle\mathcal N:\rho\rangle\le q[q\to q]$ iff $q\ge\lim\frac1n\min_VH(B^nE_B)$; this limit exists and equals the regularized entanglement of purification of $\Psi^{RB}$. (d) For arbitrary inputs with feedback: the characterization (25)-(26) by clean reductions, Eq. (27) with embezzling states, and Eq. (28) with back communication, which holds iff $C\ge\max_\rho H(B)-\min_\rho H(B|R)-C_E$. (e) For arbitrary inputs without feedback, the characterization (29).
--
--   Differences from the source:
--   - reading: '=' in (17) → reducibility in both directions, the converse direction with the relative feedback channel as the source; reason: Sec. I-B, p. 3: α ≤ β and β ≤ α is a resource equivalence
--   - reading: min over isometries V : E^n → E_A E_B in (b), (c) → infimum over all finite E_A, E_B and isometries V; reason: the paper does not bound dim E_A, dim E_B
--   - reading: q(e) = liminf_{n→∞, ∃V} max{...} (23) → inf{q ≥ 0 : ⟨N:ρ⟩ ≤ q[q→q] + e[qq]} = liminf_n inf_V max{½I(R^n;B^nE_B)/n, H(B^nE_B)/n − e}, compared in EReal; (20)-(21) kept as printed alongside; reason: the printed subscript 'n → ∞, ∃V' is read as liminf over n of the infimum over V
--   - reading: 'iff q ≥ lim_n (1/n) min_V H(B^nE_B)' and 'it is the regularized EoP' in (c) → ∃ L: (1/n) min_V H(B^nE_B) → L, (1/n) E_P((Ψ^{RB})^{⊗n}) → L, and ⟨N:ρ⟩ ≤ q[q→q] iff q ≥ L; reason: makes the existence and identification of the limit explicit, as printed
--   - reading: 'a resource β' in (26) and 'a resource β_n' in (29) → β in the same class as α, with finite rates (Q₁[q→q]+Q₂[q←q]+C₂[c←c]+E[qq](+[¤¤]) for (d); without cbits for (e)); reason: the paper's instances β = [¤¤] and β = (E − e)[qq] (pp. 13-14) are of this form; 'a resource in the sense of [33]' is not otherwise pinned
--   - reading: 'for all δ > 0 there exists n > 0 …' in (e), δ not occurring in (29) → the quantifier ∀ δ > 0 kept literally (vacuous); reason: stated as printed
--   - reading: (28) 'iff C ≥ max_ρ H(B)_ρ − min_ρ H(B|R)_ρ − C_E(N)' → for every C ≥ 0, the reducibility (28) holds iff C ≥ max_ρ H(B) − min_ρ H(B|R) − C_E; reason: C is a rate of backward cbits, hence nonnegative
--   - encoding: local operations, n(1+δ) copies, error < ε, clean discards → protocols of rounds with isometric local operations and junk registers kept to the end (discarded for ≤; required to be in a fixed state for ≤_CL); ⌈(1+δ) n·rate⌉ units of each source resource; error bound ≤ ε on every required purified input; reason: isometries plus final discards are the general local operations; ≤ ε for all ε is < ε for all ε
--   - encoding: relative source ⟨N_F : ρ⟩ (accuracy guaranteed only on ρ^{⊗n}) → the protocol on m = ⌈(1+δ)n⌉ parallel uses must work for every channel η-close to N_F^{⊗m} on Φ_ρ^{⊗m}, for some tolerance η > 0 that may depend on n (exact uses, guaranteed only on the support of ρ^{⊗m}); reason: formalizes the guarantee of the relative resource and 'n(1+δ) copies of α' (p. 3)
--   - encoding: E[qq] with E possibly ∞; [¤¤] = ∪_N ⟨ϕ_N⟩ → an 'unlimited' flag allowing any finite number of ebits; an embezzling state of any rank N ≥ 1 when [¤¤] is available, and outputting some |ϕ_M⟩ when [¤¤] is a target; reason: the paper's unlimited resources
--   - encoding: a quantum channel N: A → B or equivalently an isometry A → BE → an isometric extension U (Uᴴ U = 1) with A nonempty; reason: Stinespring; excludes only the zero-dimensional input, where the maxima over ρ are empty
-- source:
--   Bennett, Devetak, Harrow, Shor, Winter, The quantum reverse Shannon theorem and resource tradeoffs for simulating quantum channels, arXiv:0912.5537v5, Theorem 3, pp. 8-9

import Definitions.hex_b4.hex_24.Def_QReverseShannon_QRST

/-!
Bennett, Devetak, Harrow, Shor, Winter, *The quantum reverse Shannon theorem and resource
tradeoffs for simulating quantum channels*, arXiv:0912.5537v5, Theorem 3 (Quantum Reverse Shannon
Theorem), pp. 8-9, parts (a)-(e). The parts are the propositions `QRST_a` … `QRST_e`.
-/

namespace QReverseShannon

/-- **Theorem 3 (Quantum Reverse Shannon Theorem).** For every channel `N : A → B` given by an
isometric extension `U : A → B ⊗ E`, all five parts (a)-(e) hold. -/
theorem theorem_3 {A B E : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] (U : Matrix (B × E) A ℂ) (hU : IsIsometry U) :
    QRST_a U ∧ QRST_b U ∧ QRST_c U ∧ QRST_d U ∧ QRST_e U := by sorry

end QReverseShannon
