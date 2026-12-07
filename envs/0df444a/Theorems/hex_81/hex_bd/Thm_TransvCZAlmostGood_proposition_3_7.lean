-- Prove2me | Theorems.hex_81.hex_bd.Thm_TransvCZAlmostGood_proposition_3_7
-- name    : TransvCZAlmostGood.proposition_3_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:50.445024+00:00
-- url     : https://prove2.me/theorems/81bd7530-be19-5a43-8a60-e61037ea37f5
-- title:
--   Proposition 3.7 — naturality of the carrier map
-- statement:
--   For cell posets $X,Y$ and an order-preserving map $f:X\to Y$, the carrier map $s$ (sending a chain $[\sigma_0,\dots,\sigma_k]$ to its top cell $\sigma_k$) commutes with subdivision:
--   $$s\circ\operatorname{sd}f=f\circ s:\ \operatorname{sd}X\to Y.$$
--   Thus $s$ is a natural transformation from the subdivision functor to the identity.
--
--   Differences from the source:
--   - generalization: cell posets X, Y → arbitrary partial orders X, Y; reason: the identity only uses the order; cell posets are a special case
--   - reading: sd f[σ_0,…,σ_k] = [f(σ_0),…,f(σ_k)] → the image chain {f(σ_0),…,f(σ_k)} (repeated cells merged); reason: for an order-preserving f that is not injective the listed cells can repeat; as a simplex of sd Y the chain is the set of its distinct cells
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Proposition 3.7, eq. (3.19), p. 11

import Mathlib
import Definitions.hex_1e.hex_23.Def_TransvCZAlmostGood_Subdivision

namespace TransvCZAlmostGood

/-- Proposition 3.7: the carrier map is natural, `s ∘ sd f = f ∘ s` (eq. (3.19)). -/
theorem proposition_3_7 {X Y : Type} [PartialOrder X] [PartialOrder Y] (f : X → Y)
    (hf : Monotone f) : carrier ∘ sdMap f hf = f ∘ carrier := by sorry

end TransvCZAlmostGood
