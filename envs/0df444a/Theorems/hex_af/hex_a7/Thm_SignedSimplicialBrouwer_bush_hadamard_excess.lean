-- Prove2me | Theorems.hex_af.hex_a7.Thm_SignedSimplicialBrouwer_bush_hadamard_excess
-- name    : SignedSimplicialBrouwer.bush_hadamard_excess
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:54:32.467915+00:00
-- url     : https://prove2.me/theorems/afa7ec84-6a03-5ff0-b728-6566e571ff06
-- title:
--   Bush hadamard excess: Exact Sylvester-Bush Hadamard excess S_{k_d} - f_r (cleared by 2):
-- statement:
--   Exact Sylvester-Bush Hadamard excess S_{k_d} - f_r (cleared by 2):
--       2 * (k_d*(r + q*t) - q^2*t) = (2*k_d + q - 1)*r + 2*(q - 1),
--       where 2*k_d = q*(q + 1) and q^2*t = r + 2.
--       In particular, the linear slope in r exceeds the cone-Brouwer slope k_d by (q - 1)/2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedSimplicialBrouwer.bush_hadamard_excess` from `lean/SignedSimplicialBrouwer.lean` (`ARR-2026-3W51NF37VT99BBXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Higher-Dimensional Signed and Hermitian Simplicial Brouwer Chasm: Universal Ridge-Degree-2 Realization, Bush-Hadamard Blowups, and Linear-Hypergraph Spectra", AIRR.SCIENCE record ARR-2026-3W51NF37VT99BBXD, https://airr.science/papers/ARR-2026-3W51NF37VT99BBXD/ â€” lean/SignedSimplicialBrouwer.lean#L119-L127

theorem SignedSimplicialBrouwer.bush_hadamard_excess (q t : Int) :
    let r := q * q * t - 2
    let two_kd := q * (q + 1)
    two_kd * (r + q * t) - 2 * (q * q * t) = (two_kd + q - 1) * r + 2 * (q - 1) := by sorry
