-- Prove2me | Theorems.hex_97.hex_04.Thm_BkmEntropicCurvature_thm05_t1t2_artanh_half_bound
-- name    : BkmEntropicCurvature.thm05_t1t2_artanh_half_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:14:34.67213+00:00
-- url     : https://prove2.me/theorems/9704a976-5f54-5cec-aa52-1074c9575de8
-- title:
--   Thm05 t1t2 artanh half bound: Theorem 5: Exact T1 = T2 rational artanh bound identity:
-- statement:
--   Theorem 5: Exact T1 = T2 rational artanh bound identity:
--       For r = p/q in (0,1) and any rational a = an/ad > p/q (i.e. an*q > ad*p),
--       the cleared numerator of (1/2) - ((1-r^2)/(2*r^2))*(r/((1-r^2)*a) - 1) is strictly positive,
--       certifying ((1-r^2)/(2*r^2))*(rho_m^2 - 1) < 1/2 identically from artanh(r) > r!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BkmEntropicCurvature.thm05_t1t2_artanh_half_bound` from `lean/BkmEntropicCurvatureChiralDiodes.lean` (`ARR-2026-4DESMNGY8Z9ZTTED`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial BKM Entropic Ricci Curvature of Non-Detailed-Balance Lindblad Semigroups: Universal Hyperbolic Commutator Law, Persistent (1/3)eta^2 Optical Bloch A", AIRR.SCIENCE record ARR-2026-4DESMNGY8Z9ZTTED, https://airr.science/papers/ARR-2026-4DESMNGY8Z9ZTTED/ — lean/BkmEntropicCurvatureChiralDiodes.lean#L112-L122

theorem BkmEntropicCurvature.thm05_t1t2_artanh_half_bound (p q an ad : Int)
    (hp : p > 0) (hq : q > p) (hgt : an * q > ad * p) :
    (q * (an * q - ad * p) > 0) /\
    (an * p * p * q - (ad * p * q * q - an * (q * q - p * p) * q) = q * (an * q - ad * p) * q) := by sorry
