-- Prove2me | Theorems.hex_6c.hex_9b.Thm_QMAQCMASpecForr_lemma_11_2
-- name    : QMAQCMASpecForr.lemma_11_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:49:43.065877+00:00
-- url     : https://prove2.me/theorems/6c9bf621-1929-5295-9580-85cfd0e7576a
-- title:
--   Lemma 11.2 (corrected: the right side queries the complement of U; Strong includes y = 0^n) (p. 52): the purified oracle reproduces the Strong average
-- statement:
--   For every query algorithm $\mathcal A$ querying $U$: $\mathrm{Tr}_{US}[\mathcal A^{\mathcal V_1^\dagger\mathcal V_2\mathcal V_1}(|0,\mathrm{init}\rangle\langle0,\mathrm{init}|)]=\mathbb E_{(S,U)\sim\mathsf{Strong}}[\mathcal A^{U^c}(|0\rangle\langle0|)]$, where $U^c=\{0,1\}^n\setminus U$. The page prints $\mathcal A^U$ on the right (88); with $\mathcal V_1$ as printed (86) the purified oracle answers $U(y)=1$ with probability $\frac12e^{-\kappa\gamma_y}$, i.e. it purifies the complement of $\mathsf{Strong}$'s $U$.
--
--   Differences from the source:
--   - correction: E_{S,U}[A^U(|0><0|)] (88) → E_{(S,U) ~ Strong}[A^{U^c}(|0><0|)], U^c = {0,1}^n \ U; reason: evidence: (86) maps |⊥> to sqrt(1 - q)|0> + sqrt(q)|1>, q = (1/2)e^{-kappa gamma_y}, so U(y) = 1 with probability (1/2)e^{-kappa gamma_y}, while Definition 7.2 puts y in U with probability 1 - (1/2)e^{-kappa gamma_y}. Counterexample to the printed form: n = 1, l = 1 (gamma_y = 1), one query to (|0,1> + |1,1>)/sqrt 2 followed by a Hadamard on b: outcome 0 has probability 1 - e^{-kappa}/2 on the left and e^{-kappa}/2 on the right. (86), (87), (92) are kept as printed because Part IV uses them; complementing U is a fixed known gate, so the later bounds are unaffected
--   - correction: Definition 7.2(b): each y in {0,1}^n \ {0^n} is added to U with probability 1 - (1/2)e^{-kappa gamma_y} → every y including 0^n (probability 1 - (1/2)e^{-kappa l} at y = 0^n); reason: evidence: the remark after Definition 7.2 (p. 32) gives 0^n the probability 1 - e^{kappa l}/2 (sign typo); the proof of Claim 7.8 uses E_U[Pi_U] = Diag(1 - (1/2)e^{-kappa gamma_y}) over all y (p. 35); the purification (86) ranges over all y (p. 52). Under the literal (b), Claim 7.8 fails at kappa = 0 (A^S = id/2 > M^S = id/2 - |+^n><+^n|/2) and Lemma 11.2 fails for a query at 0^n
--   - encoding: 'for all query algorithms A' → U-only QAlg (arbitrary unitaries, every oracle gate to U) started from |0>; reason: the lemma concerns algorithms querying U
--   - encoding: the qubit U_y with bases {|⊥>, |⊤>} and {|0>, |1>} → one computational basis, |0> = |⊥> = false, |1> = |⊤> = true; reason: needed to compose V_1^† V_2 V_1; it is the reading under which (92) equals V_1^† V_2 V_1 as in (94)
--   - encoding: l-boson space with the position Fock basis of (45) and momentum operators defined by (48) → C^{Fock n l} with coordinates the momentum Fock basis, momentum ladder operators acting as in (45), position operators by inverting (48); reason: Section 8.3: the momentum Fock basis is the exact analog of the position one; the Hadamard relation (48) holds in both descriptions, so the operators coincide
--   - encoding: sum over multisets S of size l → sum over l-tuples weighted by prod_x l_x!/l!; reason: a multiset with multiplicities l_x has exactly l!/prod_x l_x! orderings
-- source:
--   arXiv:2511.09551v2, Lemma 11.2, p. 52

import Mathlib
import Definitions.hex_46.hex_60.Def_QMAQCMASpecForr_Compressed

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Lemma 11.2 (corrected: the right side queries the complement of `U`)** (arXiv:2511.09551v2,
p. 52). For every query algorithm `𝒜` querying `U`,
`Tr_{US}[𝒜^{𝒱₁†·𝒱₂·𝒱₁}(|0, init⟩⟨0, init|)] = 𝔼_{(S,U) ∼ Strong}[𝒜^{U^c}(|0⟩⟨0|)]` (88), where
`U^c = {0,1}^n ∖ U` and `Strong` includes `y = 0^n`. -/
theorem lemma_11_2 (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (W : Type) [Fintype W] [DecidableEq W]
    [Inhabited W] (A : QAlg n W) (hA : ∀ k, A.toU k = true) :
    purifiedOutput (ℓ := ℓ) A ((V1full)ᴴ * V2 * V1full) =
      strongAvgOutput ℓ A (fun U y => decide (y ∉ U)) := by sorry

end QMAQCMASpecForr
