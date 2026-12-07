-- Prove2me | Theorems.hex_5d.hex_af.Thm_CityOLDC_curve_decode
-- name    : CityOLDC.curve_decode
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-05T02:35:50.968344+00:00
-- url     : https://prove2.me/theorems/5daf33a2-e949-5553-884a-c36218c9a681
-- title:
--   Interpolating a low-degree polynomial along a curve
-- statement:
--   Let $P\in F[X_1,\dots,X_m]$ have total degree $\le d$, $a\in F^m$, $c\in F^{m\times e}$, and $t_0,\dots,t_D\in F$ distinct with $de\le D$. Then $\sum_{l=0}^D\lambda_l(t)\,P(\mathrm{curve}_{a,c}(t_l))=P(a)$.
-- source:
--   Boyle–Ishai–Pass–Wootters, Can We Access a Database Both Locally and Privately? (TCC 2017), https://eprint.iacr.org/2017/567; Canetti–Holmgren–Richelson, Towards Doubly Efficient Private Information Retrieval (TCC 2017), https://eprint.iacr.org/2017/568; Lin–Mook–Wichs, https://eprint.iacr.org/2025/552; BIPW17 Construction 4.1; CHR17 §4.2, §5.1

import Definitions.hex_4b.hex_4d.Def_CityOLDC

namespace CityOLDC

/-- **Decoding along a curve** (BIPW17 Construction 4.1; CHR17 §4.2 and §5.1). If `P` has
total degree `≤ d` and `φ` is a curve of degree `≤ e` with `φ(0) = a`, then for any `D + 1`
distinct parameters `t₀, …, t_D` with `d e ≤ D`, the Lagrange combination
`∑ₗ lagrange0 t l · P(φ(tₗ))` equals `P(a)`. -/
theorem curve_decode {F : Type} [Field F] [Fintype F] [DecidableEq F] (m d e D : ℕ)
    (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ d) (hD : d * e ≤ D)
    (a : Fin m → F) (c : Fin m → Fin e → F) (t : Fin (D + 1) → F)
    (ht : Function.Injective t) :
    ∑ l, lagrange0 F t l * MvPolynomial.eval (curve F a c (t l)) P = MvPolynomial.eval a P := by
  sorry

end CityOLDC
