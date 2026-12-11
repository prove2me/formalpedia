-- Prove2me | Theorems.hex_6f.hex_c4.Thm_MFHeisGibbs_oft_filter_comparison
-- name    : MFHeisGibbs.oft_filter_comparison
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T04:43:32.470234+00:00
-- url     : https://prove2.me/theorems/6fc48632-0a62-535f-8ed5-95bd65838d0b
-- title:
--   OFT Dirichlet-form comparison between a general KMS filter and the Metropolis filter
-- statement:
--   Let $H_n$ be the mean-field Heisenberg Hamiltonian on $n\ge2$ qubits, $\beta,\sigma>0$, and $f$ a KMS filter satisfying condition (4) of Raikovich–Mák–Czabán–Gilyén. Let $\mathcal E^{f}_{F,\sigma}$ be the KMS Dirichlet form of the OFT (operator Fourier transform) Lindbladian built from $f$, and $f_M$ the Metropolis reference filter. Then for every observable $X$
--   $$0\le\mathcal E^{f_M}_{F,\sigma}(X),\qquad c_\star(f)\,\mathcal E^{f_M}_{F,\sigma}(X)\le\mathcal E^{f}_{F,\sigma}(X).$$
--   This is the filter-transfer step used in Corollary 6. Proof idea: write the OFT Dirichlet form as an $\omega$-integral of coherent Dirichlet forms with nonnegative weight $w_f(\omega)$, each nonnegative by Lemma 1, and use the pointwise bound $c_\star(f)w_{f_M}\le w_f$.

import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_f8.hex_e2.Def_MFHeisGibbs_KMS

namespace MFHeisGibbs

/-- **OFT filter comparison** (used for (130)–(132) of Corollary 6), Raikovich, Mák, Czabán, Gilyén,
arXiv:2610.06818 (version dated November 3, 2026, sha256 164d57ba…), pp.53–55. For a KMS filter `f`
with (4), the OFT Dirichlet form of `f` dominates `c⋆` times the Metropolis OFT Dirichlet form, which
is nonnegative: `0 ≤ E_{F,σ}^{f_M}(X)` and `c⋆ E_{F,σ}^{f_M}(X) ≤ E_{F,σ}^{f}(X)` for every `X`. -/
theorem oft_filter_comparison (f : ℝ → ℂ) (hf : IsKMSFilter f) (β : ℝ) (hβ : 0 < β) (s : ℝ)
    (hs : 0 < s) (n : ℕ) (hn : 2 ≤ n) (X : Op n) :
    0 ≤ dirichlet β (LF β s fM n) X ∧
      cStar f * dirichlet β (LF β s fM n) X ≤ dirichlet β (LF β s f n) X := by sorry

end MFHeisGibbs
