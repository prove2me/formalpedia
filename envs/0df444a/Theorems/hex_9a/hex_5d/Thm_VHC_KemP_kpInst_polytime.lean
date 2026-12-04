-- Prove2me | Theorems.hex_9a.hex_5d.Thm_VHC_KemP_kpInst_polytime
-- name    : VHC.KemP.kpInst_polytime
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:14:31.2671+00:00
-- url     : https://prove2.me/theorems/9a5db754-e062-5b82-afc2-e61e99e6d221
-- title:
--   The Kemeny$'$-CCAV construction is polynomial-time on codes
-- statement:
--   There is a function $f$ on strings over `VHC.Sym` that is polynomial-time computable in Cook's model, with $f(\mathrm{code}(x)) = \mathrm{code}(\texttt{kpInst}(x))$ for every Vertex-Cover-Member-Add instance $x$ and $f(s) = \varepsilon$ for every string $s$ that codes no instance.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover, Narváez, Very Hard Electoral Control Problems, AAAI 2019, https://arxiv.org/abs/1811.05438, Section 3 (Theorem 7) and Appendix (Feedback-Arc-Set-Member-Add-Arcs, proof of Theorem 7); Hemaspaandra–Spakowski–Vogel 2005, Lemma 4.8

import Definitions.hex_a9.hex_b5.Def_VHC_KemPCCAV

namespace VHC.KemP

/-- The construction is computable in polynomial time on codes: some polynomial-time `f` maps
the code of every Vertex-Cover-Member-Add instance `x` to the code of `kpInst x`, and every
string that codes no instance to the empty string. -/
theorem kpInst_polytime :
    ∃ f : List Sym → List Sym, CookPvsNP.PolyTimeComputable f ∧
      (∀ x : List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ, f (Code.code x) = Code.code (kpInst x)) ∧
      ∀ s : List Sym, (∀ x : List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ, s ≠ Code.code x) →
        f s = [] := by sorry

end VHC.KemP
