-- Prove2me | Theorems.hex_a4.hex_12.Thm_QuditUnruh_theorem_16
-- name    : QuditUnruh.theorem_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:04.914153+00:00
-- url     : https://prove2.me/theorems/a412799d-7cc8-5470-8be9-155bacaf1e61
-- title:
--   Theorem 16 — private dynamic capacity region of the qudit Unruh channel (corrected: sign of the sum in (86))
-- statement:
--   For $d\ge2$ and $z\in[0,1)$, the series below converge for every $\nu\in\Delta_d$, and the private dynamic capacity region (19) of the qudit Unruh channel is the convex hull of the union over $\nu\in\Delta_d$ of the regions
--   $$R+P\le\sum_{k\ge1}p_k(z)\Big(H(B)_{\rho_k}+\sum_{b=1}^km_{b,k}\tfrac b{M_k}\log\tfrac b{M_k}\Big),\quad P+S\le\sum_{k\ge1}p_k(z)\big(H(B|X)_{\rho_k}-H(E|X)_{\rho_k}\big),\quad R+P+S\le\sum_{k\ge1}p_k(z)\big(H(B)_{\rho_k}-H(E|X)_{\rho_k}\big),$$
--   where $\rho_k$ is the output of $\mathrm{Cl}_{1\to k}$ for the ensemble (45) with parameter $\nu$, $m_{b,k}=\binom{k-b+d-2}{d-2}$, $M_k=\binom{k+d-1}{d}$ and $p_k(z)=(1-z)^{d+1}z^{k-1}\binom{k+d-1}{d}$.
--
--   Differences from the source:
--   - correction: (86): R + P ≤ Σ_k p_k(z)(H(B)_{ρ_k} − Σ_{b=1}^k m_{b,k}(b/M_k) log(b/M_k)) → R + P ≤ Σ_k p_k(z)(H(B)_{ρ_k} + Σ_{b=1}^k m_{b,k}(b/M_k) log(b/M_k)); reason: the proof bounds R + P ≤ I(YX;B) = H(B) − H(B|XY) with H(B|XY) = Σ_k −p_k log p_k + p_k H(Cl_{1→k}(|1⟩⟨1|)) (95)-(96), and H(Cl_{1→k}(|1⟩⟨1|)) = −Σ_b m_{b,k}(b/M_k) log(b/M_k) ≥ 0 by the eigenvalues b/M_k with multiplicities m_{b,k} (31)-(34); line (97) drops this minus sign (d = 3, k = 2: H = 1.0397 nats while the printed sum is −1.0397). As printed, the region allows R + P up to Σ_k p_k(log C(k+d−1,d−1) + H_k), above the classical capacity Σ_k p_k(log C(k+d−1,d−1) − H_k) whenever z > 0 (see DISPROOF.md); at z = 0 both readings agree
--   - reading: the ensemble parameters μ_1, …, μ_{d−1} with 1 − Σ μ_i in (45), and μ_1, …, μ_d in (51), (68), (72) → one probability vector p ∈ Δ_d (stdSimplex ℝ (Fin d)), cyclic shifts by Fin d subtraction; reason: both parametrizations describe the same probability vector; the paper uses them interchangeably
--   - reading: "ρ_k is the output state of a 1 → k universal qudit cloner with an input state of the form (45)" → entropies of clonerV d k on ens45 d ν (canonical purifications); reason: the proof (p. 19) notes that (84) and (45) give the same H(B), H(B|X), H(E|X); these depend only on the marginals
--   - encoding: the qudit Unruh channel of Definition 1 (two-mode squeezers (2) with acceleration r), acting on single-excitation inputs → the channel of the explicit isometry (3) (unruhV d z) from ℂ^d into the tensor product of Bob's and Eve's d-mode Fock spaces, basis Fin d → ℕ, with z = tanh² r ∈ [0,1); reason: Eq. (3) is the paper's own formula for the squeezers on single-excitation inputs (quoted from [3]); 1/cosh^{d+1} r = (1−z)^{(d+1)/2} and tanh^{k−1} r = z^{(k−1)/2}; r ≥ 0 ↔ z ∈ [0,1); same channel
--   - encoding: the series Σ_{k=1}^∞ p_k(z)(…) written by their values → tsum over k ≥ 1, with summability of each series asserted as an extra conjunct of the conclusion; reason: the series converge (|terms| ≤ p_k(z)·O(log k)); asserting it rules out the default value 0 of a non-summable tsum
--   - encoding: states (24) with input states ρ_{x,y} → PrivEnsemble with density matrices ρ_{x,y}, conditional entropies, FiniteEntropies; reason: this is the class of states (24); finiteness excludes no state of this channel
--   - encoding: entropies of infinite-dimensional output states → matrices over a countable basis, von Neumann entropy in [0,∞] defined through spectral decompositions in an orthonormal basis of ℓ², and a state enters a region only when the entropies it uses are finite (FiniteEntropies); reason: Lean has no trace-class functional calculus; for every input of these channels the entropies are finite, so the finiteness clause excludes no state
--   - encoding: logarithm of unspecified base (base d in the figures) → natural logarithm (Real.log, Real.negMulLog with 0 log 0 = 0); reason: every region and point is linear in the entropies, so a change of base rescales both sides of each identity by the same factor
--   - encoding: closure of the union (bar over ⋃ in (10), (12), (15), (19)) → closure of the union over n ≥ 1 of (1/n)·C^(1)(N^{⊗n}), tensor powers via the product isometry tensorPow; reason: same definition; the overline is in the PDF but lost in the text layer
-- source:
--   Jochym-O'Connor, Brádler, Wilde, Trade-off coding for universal qudit cloners motivated by the Unruh effect, arXiv:1103.0286v2, Theorem 16, p. 19

import Mathlib
import Definitions.hex_e0.hex_00.Def_QuditUnruh_Channel
import Definitions.hex_cc.hex_fa.Def_QuditUnruh_UnruhCloner
import Definitions.hex_12.hex_9e.Def_QuditUnruh_Regions
import Definitions.hex_5a.hex_87.Def_QuditUnruh_Tradeoff

/-!
Jochym-O'Connor, Brádler, Wilde, arXiv:1103.0286v2, Theorem 16, p. 19:
"The private dynamic capacity region for the qudit Unruh channel is given by the convex hull of
the regions characterized by the following set of inequalities, where R is the rate of classical
public communication, P is the rate of classical private communication, and S is the rate of
secret key generation:
`R + P ≤ ∑_{k=1}^∞ p_k(z)(H(B)_{ρ_k} − ∑_{b=1}^k m_{b,k} (b/M_k) log(b/M_k))` (86),
`P + S ≤ ∑_{k=1}^∞ p_k(z)(H(B|X)_{ρ_k} − H(E|X)_{ρ_k})` (87),
`R + P + S ≤ ∑_{k=1}^∞ p_k(z)(H(B)_{ρ_k} − H(E|X)_{ρ_k})` (88).
`ρ_k` is the output state of a 1 → k universal qudit cloner with an input state of the form
(45), `m_b = C((k−b)+d−2, d−2)`, and `M_k = C(k+d−1, d)`."

Correction of (86) (sign typo inherited from (97)): the proof bounds `R + P ≤ I(YX;B) =
H(B) − H(B|XY)` with `H(B|XY) = ∑_k −p_k log p_k + p_k H(Cl_{1→k}(|1⟩⟨1|))` ((95)-(96)), and
`H(Cl_{1→k}(|1⟩⟨1|)) = −∑_b m_{b,k}(b/M_k) log(b/M_k) ≥ 0` (eigenvalues `b/M_k` with
multiplicities `m_{b,k}`, Eqs. (31)-(34)); the last line (97) drops this minus sign. The
corrected (86) is `R + P ≤ ∑_k p_k(z)(H(B)_{ρ_k} + ∑_b m_{b,k}(b/M_k) log(b/M_k))`. As printed,
the bound exceeds the classical capacity whenever `z > 0`; at `z = 0` both agree.
-/

namespace QuditUnruh

/-- **Theorem 16** (corrected: sign of the sum in (86)). For `d ≥ 2` and `z ∈ [0, 1)`: the
series in (86)-(88) converge for every `ν ∈ Δ_d`, and the private dynamic capacity region (19)
of the qudit Unruh channel is the convex hull of the union over `ν ∈ Δ_d` of the regions
(86)-(88), with (86) read as
`R + P ≤ ∑_k p_k(z)(H(B)_{ρ_k} + ∑_{b=1}^k m_{b,k}(b/M_k) log(b/M_k))`. -/
theorem theorem_16 (d : ℕ) (hd : 2 ≤ d) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (∀ p ∈ stdSimplex ℝ (Fin d),
      Summable (fun k : ℕ => termRP d z p (k + 1)) ∧
      Summable (fun k : ℕ => termBXE d z p (k + 1)) ∧
      Summable (fun k : ℕ => termBE d z p (k + 1))) ∧
    capRPS (unruhV d z) =
      convexHull ℝ (⋃ p ∈ stdSimplex ℝ (Fin d), unruhRegionRPS d z p) := by sorry

end QuditUnruh
