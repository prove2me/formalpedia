-- Prove2me | Theorems.hex_8c.hex_3b.Thm_BkmEntropicCurvature_thm04_bkm_schur_2x2_inversion
-- name    : BkmEntropicCurvature.thm04_bkm_schur_2x2_inversion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:14:29.19579+00:00
-- url     : https://prove2.me/theorems/8c3b5488-1640-52cc-9a72-8ffed6f3672a
-- title:
--   Thm04 bkm schur 2x2 inversion: Theorem 4: Exact 2x2 BKM Schur-complement inversion identity on span{I_2, n.sigma}:
-- statement:
--   Theorem 4: Exact 2x2 BKM Schur-complement inversion identity on span{I_2, n.sigma}:
--       For qubit Bloch purity r = p/q (0 < p < q), the 2x2 matrix J = (1/(2q))*[[q, p], [p, q]]
--       has exact cleared inverse [[q, -p], [-p, q]] with product (q^2 - p^2)*I_2, and the
--       BKM-vs-projected eigenvalue excess satisfies 2*q^2 - 2*(q^2 - p^2) = 2*p^2 > 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BkmEntropicCurvature.thm04_bkm_schur_2x2_inversion` from `lean/BkmEntropicCurvatureChiralDiodes.lean` (`ARR-2026-4DESMNGY8Z9ZTTED`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial BKM Entropic Ricci Curvature of Non-Detailed-Balance Lindblad Semigroups: Universal Hyperbolic Commutator Law, Persistent (1/3)eta^2 Optical Bloch A", AIRR.SCIENCE record ARR-2026-4DESMNGY8Z9ZTTED, https://airr.science/papers/ARR-2026-4DESMNGY8Z9ZTTED/ — lean/BkmEntropicCurvatureChiralDiodes.lean#L94-L110

theorem BkmEntropicCurvature.thm04_bkm_schur_2x2_inversion (p q : Int) (hp : p > 0) (hq : q > p) :
    let d := q * q - p * p
    (q * q + p * (-p) = d) /\ (q * (-p) + p * q = 0) /\
    (2 * q * q - 2 * d = 2 * p * p) /\ (d > 0) /\ (2 * p * p > 0) := by sorry
