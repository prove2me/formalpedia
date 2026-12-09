-- Prove2me | Theorems.hex_71.hex_db.Thm_SignedSimplicialBrouwer_bush_hadamard_mult_and_trace
-- name    : SignedSimplicialBrouwer.bush_hadamard_mult_and_trace
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:54:26.148626+00:00
-- url     : https://prove2.me/theorems/71dbecdf-61c4-5968-bc8a-7023b5f4f765
-- title:
--   Bush hadamard mult and trace: Exact multiplicity sum and trace of the Sylvester-Bush Hadamard blowup
-- statement:
--   Exact multiplicity sum and trace of the Sylvester-Bush Hadamard blowup
--       W_{4^d} (x) J_t - I_{4^d * t} with q = 2^d (so 4^d = q^2, m = q^2 * t, r = q^2 * t - 2,
--       k_d = q*(q + 1)/2, l_d = q*(q - 1)/2):
--       k_d + l_d = q^2 (cleared by 2: q*(q+1) + q*(q-1) = 2*q^2),
--       and trace (cleared by 2):
--       q*(q+1)*(r + q*t) + 2*q^2*(t - 1)*r + q*(q-1)*(r - q*t) = 2*q^2*t*(r + 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedSimplicialBrouwer.bush_hadamard_mult_and_trace` from `lean/SignedSimplicialBrouwer.lean` (`ARR-2026-3W51NF37VT99BBXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Higher-Dimensional Signed and Hermitian Simplicial Brouwer Chasm: Universal Ridge-Degree-2 Realization, Bush-Hadamard Blowups, and Linear-Hypergraph Spectra", AIRR.SCIENCE record ARR-2026-3W51NF37VT99BBXD, https://airr.science/papers/ARR-2026-3W51NF37VT99BBXD/ â€” lean/SignedSimplicialBrouwer.lean#L106-L117

theorem SignedSimplicialBrouwer.bush_hadamard_mult_and_trace (q t : Int) :
    let r := q * q * t - 2
    q * (q + 1) + q * (q - 1) = 2 * q * q
    ∧ q * (q + 1) * (r + q * t) + 2 * q * q * (t - 1) * r + q * (q - 1) * (r - q * t)
      = 2 * q * q * t * (r + 1) := by sorry
