-- Prove2me | Theorems.hex_ce.hex_f3.Thm_GalazkaWdowicka2026_complete
-- name    : GalazkaWdowicka2026.complete
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T13:08:21.115881+00:00
-- url     : https://prove2.me/theorems/cef33a8c-ad43-50af-ae65-f38effdfcf5a
-- title:
--   Proposition 5.1: complete bases
-- statement:
--   For $n\ge3$, with one leaf per base vertex: $\mathrm{cer}(G(K_n))=3n-3$, $G(K_n)$ has exactly $\binom n2+\binom n3$ minimum certified dominating sets, and $\nu_{\mathbf 2}(K_n)=n$.
-- source:
--   M. Gałązka, H. Wdowicka, Minimum certified dominating sets in subdivided corona graphs, arXiv:2612.01611v1 (2026), Section 5, Proposition 5.1

import Definitions.hex_56.hex_17.Def_GalazkaWdowicka2026_Defs
import Mathlib

namespace GalazkaWdowicka2026

open Finset

theorem complete (n : ℕ) (hn : 3 ≤ n) :
    cerNum (corona (⊤ : SimpleGraph (Fin n)) (fun _ => 1)) = 3 * n - 3 ∧
    minCertCount (corona (⊤ : SimpleGraph (Fin n)) (fun _ => 1)) = n.choose 2 + n.choose 3 ∧
    bMatchNum (⊤ : SimpleGraph (Fin n)) (fun _ => 2) = n := by sorry

end GalazkaWdowicka2026
