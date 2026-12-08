-- Prove2me | Theorems.hex_a1.hex_79.Thm_SmithSmolinAddExt_lemma_4
-- name    : SmithSmolinAddExt.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:40.942098+00:00
-- url     : https://prove2.me/theorems/a179702e-fb40-5f87-ad14-a673ef50c1b4
-- title:
--   Lemma 4: a convex combination of degradable channels has a flagged degradable extension, and $Q(\mathcal N)\le\sum_ip_iQ^{(1)}(\mathcal N_i)$
-- statement:
--   Let $I$ be a finite set, $p$ a probability vector on $I$, and $\mathcal N_i:A\to B$ degradable channels. If $\mathcal N=\sum_ip_i\mathcal N_i$, then the flagged channel
--   $$\mathcal T=\sum_ip_i\mathcal N_i\otimes|i\rangle\langle i|$$
--   is a degradable extension of $\mathcal N$ (some channel $\mathcal R$ has $\mathcal R\circ\mathcal T=\mathcal N$, $\mathcal T$ is degradable and $Q(\mathcal T)=Q^{(1)}(\mathcal T)$), and
--   $$Q(\mathcal N)\le\sum_ip_iQ^{(1)}(\mathcal N_i).$$
--
--   Differences from the source:
--   - encoding: Q(N) = lim_n (1/n) max_φ I_c(N^{⊗n}, φ) (Eq. (1)) → Qcap N = sup_{n ≥ 1} (1/n) Q^(1)(N^{⊗n}); reason: Q^(1)(N^{⊗n}) is superadditive (product inputs) and at most n log₂|B|, so by Fekete's lemma the limit exists and equals the supremum; no default value is involved
--   - encoding: Q^(1)(N) = max_φ I_c(N, φ), I_c defined through a purification (Eqs. (2), (5)) → Q1 N = supremum over density operators φ of S(N(φ)) − S(N̂(φ)), N̂ the complementary channel of the canonical isometric extension, S in bits; reason: for a purification of φ, S(AB) of the output equals S(N̂(φ)) and S(B) = S(N(φ)) (the paper's own form in Eqs. (17), (34)); any isometric extension gives the same entropies; the maximum is attained by compactness
--   - encoding: quantum channels; N = R ∘ T → Kraus-form WildeQIT.QChannel between finite types; N = R ∘ T as equality of the maps on every operator; reason: every finite-dimensional CPTP map has a Kraus form; linear maps that agree on density operators agree on all operators
-- source:
--   Smith, Smolin, Additive extensions of a quantum channel, arXiv:0712.2471v1, Lemma 4, PDF p. 2

import Mathlib
import Definitions.hex_e0.hex_9a.Def_SmithSmolinAddExt_Extensions
import Definitions.hex_5d.hex_15.Def_SmithSmolinAddExt_Flagged

/-!
Smith, Smolin, *Additive extensions of a quantum channel*, arXiv:0712.2471v1, Lemma 4, PDF p. 2.
-/

namespace SmithSmolinAddExt

open WildeQIT

/-- **Lemma 4** (arXiv:0712.2471v1, PDF p. 2, Eqs. (9)-(11)): "Suppose we have `N = Σᵢ pᵢ Nᵢ`, where
`Nᵢ` is degradable with degrading map `Dᵢ`. Then `T = Σᵢ pᵢ Nᵢ ⊗ |i⟩⟨i|` is a degradable extension
of `N`, and `Q(N) ≤ Σᵢ pᵢ Q^(1)(Nᵢ)`." For any finite index set, probability vector `p` and
degradable channels `Nᵢ : A → B`; `N = Σᵢ pᵢ Nᵢ` as maps. Both conclusions. -/
theorem lemma_4 {I a b : Type} [Fintype I] [DecidableEq I] [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (p : ProbVec I) (Ns : I → QChannel a b)
    (hdeg : ∀ i, WildeQIT.Degradable.IsDegradable (Ns i)) (N : QChannel a b)
    (hN : ∀ X : Matrix a a ℂ, N.apply X = ∑ i, ((p.p i : ℝ) : ℂ) • (Ns i).apply X) :
    IsDegradableExtension (flagged p Ns) N ∧ Qcap N ≤ ∑ i, p.p i * Q1 (Ns i) := by sorry

end SmithSmolinAddExt
