-- Prove2me | Theorems.hex_6e.hex_bd.Thm_SignedSimplicialBrouwer_intersecting_cs_square_completion
-- name    : SignedSimplicialBrouwer.intersecting_cs_square_completion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:53:33.777922+00:00
-- url     : https://prove2.me/theorems/6ebd69f7-663c-5b6e-9ebe-9dc80743e9b4
-- title:
--   Intersecting cs square completion: Exact square completion for the k-sum Cauchy-Schwarz ceiling on an m-edge
-- statement:
--   Exact square completion for the k-sum Cauchy-Schwarz ceiling on an m-edge
--       pairwise-intersecting (r+1)-uniform linear hypergraph (Tr(G) = m*(r+1),
--       Tr(G^2) = m*(r+1)^2 + m*(m-1)):
--       m * ( (m - k)*s^2 + k*(m*(r+1) - s)^2 - k*(m - k)*(m*(r+1)^2 + m*(m-1)) )
--       = m^2 * ( (s - k*(r+1))^2 - k*(m - k)*(m - 1) ).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedSimplicialBrouwer.intersecting_cs_square_completion` from `lean/SignedSimplicialBrouwer.lean` (`ARR-2026-3W51NF37VT99BBXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Higher-Dimensional Signed and Hermitian Simplicial Brouwer Chasm: Universal Ridge-Degree-2 Realization, Bush-Hadamard Blowups, and Linear-Hypergraph Spectra", AIRR.SCIENCE record ARR-2026-3W51NF37VT99BBXD, https://airr.science/papers/ARR-2026-3W51NF37VT99BBXD/ â€” lean/SignedSimplicialBrouwer.lean#L43-L52

theorem SignedSimplicialBrouwer.intersecting_cs_square_completion (m r k s : Int) :
    (m - k) * s * s + k * (m * (r + 1) - s) * (m * (r + 1) - s)
      - k * (m - k) * (m * (r + 1) * (r + 1) + m * (m - 1))
    = m * ((s - k * (r + 1)) * (s - k * (r + 1)) - k * (m - k) * (m - 1)) := by sorry
