-- Prove2me | Theorems.hex_69.hex_af.Thm_F70PaleyBasis_thm6_spectral_multiplicity_trace_and_det_identities
-- name    : F70PaleyBasis.thm6_spectral_multiplicity_trace_and_det_identities
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:30:13.812309+00:00
-- url     : https://prove2.me/theorems/69afd5f9-3fe1-5a9b-949f-e194f08b0b12
-- title:
--   Thm6 spectral multiplicity trace and det identities: Theorem 6 (Exact Universal Multiplicity, Trace, and Determinant Identities):
-- statement:
--   Theorem 6 (Exact Universal Multiplicity, Trace, and Determinant Identities):
--       For every odd integer q = 2t + 1 (m = (q^2 - 1)/2 = 2t(t+1)):
--         - Eigenspace multiplicities sum to m and weighted trace equals m(q + 1);
--         - Full-group multiplicities sum to q^2 - 1 and weighted trace equals q(q^2 - 1);
--         - Determinant exponent identity: 2 * binom(q, 2) = (q^2 - q - 2) + 2 = q(q - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F70PaleyBasis.thm6_spectral_multiplicity_trace_and_det_identities` from `src/lean/PaleyFourierBasisInversionCore.lean` (`ARR-2026-2CJ7TX3JG69BDSTV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Explicit Sparse Ternary Inversion, Exact Three-Eigenvalue Gram Spectrum, and Rational Lowdin Orthonormalization of Optimal-Eigenfunction Bases in Square-Order P", AIRR.SCIENCE record ARR-2026-2CJ7TX3JG69BDSTV, https://airr.science/papers/ARR-2026-2CJ7TX3JG69BDSTV/ â€” src/lean/PaleyFourierBasisInversionCore.lean#L326-L370

import Definitions.hex_74.hex_cd.Def_PaleyFourierBasisInversionCore_9BDSTV

open F70PaleyBasis

theorem F70PaleyBasis.thm6_spectral_multiplicity_trace_and_det_identities (t : Int) :
    let q : Int := 2 * t + 1
    let m : Int := 2 * t * (t + 1)
    let m1 : Int := t
    let mq : Int := 2 * t * t + t - 1
    let mq2 : Int := 1
    m1 + mq + mq2 = m ∧
    1 * m1 + q * mq + (q * q) * mq2 = m * (q + 1) ∧
    q + (q * q - q - 2) + 1 = q * q - 1 ∧
    1 * q + q * (q * q - q - 2) + (q * q) * 1 = q * (q * q - 1) ∧
    (q * q - q - 2) + 2 = q * (q - 1) := by sorry
