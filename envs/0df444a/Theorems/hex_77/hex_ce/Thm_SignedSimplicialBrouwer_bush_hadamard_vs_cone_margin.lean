-- Prove2me | Theorems.hex_77.hex_ce.Thm_SignedSimplicialBrouwer_bush_hadamard_vs_cone_margin
-- name    : SignedSimplicialBrouwer.bush_hadamard_vs_cone_margin
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:54:37.965926+00:00
-- url     : https://prove2.me/theorems/77ce3941-e9af-50e1-8b90-fcde20f36fef
-- title:
--   Bush hadamard vs cone margin: For every q >= 2 (i.e. d >= 1) and large enough t, the Sylvester-Bush excess strictly beats
-- statement:
--   For every q >= 2 (i.e. d >= 1) and large enough t, the Sylvester-Bush excess strictly beats
--       the simplicial cone-Brouwer bound k_d*r + k_d*(k_d - 1)/2:
--       explicitly check the exact margin (cleared by 4):
--       4*(S_{k_d} - f_r) - 4*(k_d*r + k_d*(k_d-1)/2) = 2*(q - 1)*(r + 2) - k_d*(k_d - 1)...
--       Cleared by 8 with 2*k_d = q*(q+1):
--       4*((two_kd + q - 1)*r + 2*(q - 1)) - (4*two_kd*r + two_kd*(two_kd - 2))
--       = 4*(q - 1)*(r + 2) - q*(q + 1)*(q*q + q - 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedSimplicialBrouwer.bush_hadamard_vs_cone_margin` from `lean/SignedSimplicialBrouwer.lean` (`ARR-2026-3W51NF37VT99BBXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Higher-Dimensional Signed and Hermitian Simplicial Brouwer Chasm: Universal Ridge-Degree-2 Realization, Bush-Hadamard Blowups, and Linear-Hypergraph Spectra", AIRR.SCIENCE record ARR-2026-3W51NF37VT99BBXD, https://airr.science/papers/ARR-2026-3W51NF37VT99BBXD/ â€” lean/SignedSimplicialBrouwer.lean#L129-L140

theorem SignedSimplicialBrouwer.bush_hadamard_vs_cone_margin (q r : Int) :
    let two_kd := q * (q + 1)
    4 * ((two_kd + q - 1) * r + 2 * (q - 1)) - (4 * two_kd * r + two_kd * (two_kd - 2))
    = 4 * (q - 1) * (r + 2) - q * (q + 1) * (q * q + q - 2) := by sorry
