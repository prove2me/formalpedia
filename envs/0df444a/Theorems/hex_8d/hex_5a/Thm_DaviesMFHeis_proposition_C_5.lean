-- Prove2me | Theorems.hex_8d.hex_5a.Thm_DaviesMFHeis_proposition_C_5
-- name    : DaviesMFHeis.proposition_C_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:15.003562+00:00
-- url     : https://prove2.me/theorems/8d5ab974-0f10-5bd8-8f1e-dde7e5fa8001
-- title:
--   Proposition C.5 — the Pauli twirl of $(S^2_{\rm tot})^k$, $k=0,1,2$
-- statement:
--   **Proposition C.5 (twirling powers of $S^2_{\rm tot}$).** For $n$ sites, with the Pauli twirl $\mathcal T(X)=\sum_i\sum_\alpha S^\alpha_iXS^\alpha_i$ ($S^\alpha_i=\sigma^\alpha_i/2$):
--
--   $$\mathcal T\big((S^2_{\rm tot})^0\big)=\tfrac34n\,\mathbb 1,\qquad \mathcal T(S^2_{\rm tot})=\tfrac32n\,\mathbb 1+\big(\tfrac34n-2\big)S^2_{\rm tot},$$
--   $$\mathcal T\big((S^2_{\rm tot})^2\big)=3n\,\mathbb 1+(5n-6)\,S^2_{\rm tot}+\big(\tfrac34n-4\big)(S^2_{\rm tot})^2 .$$
--
--   These identities give the entries of the coarse-grained generator (Proposition 3.10).
--
--   Differences from the source: none.
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Proposition C.5, p. 35

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Proposition C.5** (p. 35). `T((S²_tot)^0) = (3/4) n·1`,
`T(S²_tot) = (3/2) n·1 + ((3/4) n − 2) S²_tot`,
`T((S²_tot)²) = 3n·1 + (5n − 6) S²_tot + ((3/4) n − 4)(S²_tot)²`. -/
theorem proposition_C_5 (n : ℕ) :
    pauliTwirl n 1 = ((3 / 4 : ℂ) * n) • (1 : Op n) ∧
    pauliTwirl n (S2tot n) =
      ((3 / 2 : ℂ) * n) • (1 : Op n) + ((3 / 4 : ℂ) * n - 2) • S2tot n ∧
    pauliTwirl n (S2tot n * S2tot n) =
      ((3 : ℂ) * n) • (1 : Op n) + ((5 : ℂ) * n - 6) • S2tot n +
        ((3 / 4 : ℂ) * n - 4) • (S2tot n * S2tot n) := by sorry

end DaviesMFHeis
