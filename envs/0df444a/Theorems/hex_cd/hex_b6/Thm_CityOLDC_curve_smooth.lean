-- Prove2me | Theorems.hex_cd.hex_b6.Thm_CityOLDC_curve_smooth
-- name    : CityOLDC.curve_smooth
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-05T02:35:55.903532+00:00
-- url     : https://prove2.me/theorems/cdb673b5-1048-5116-a568-180fb1ada3d6
-- title:
--   The Reed–Muller LDC with degree-t curves is t-smooth
-- statement:
--   For every finite field $F$ and injective nonzero nodes $\mathrm{pts}\in F^{D+1}$, $\mathrm{rmLDC}(F,m,d,t,D,\mathrm{pts})$ is $t$-smooth: for every $z$, every set $S$ of at most $t$ node indices and every $v$, $\Pr_c[\forall l\in S:\mathrm{curve}_{z,c}(\mathrm{pts}_l)=v_l]=|F|^{-m|S|}$.
-- source:
--   Boyle–Ishai–Pass–Wootters, Can We Access a Database Both Locally and Privately? (TCC 2017), https://eprint.iacr.org/2017/567; Canetti–Holmgren–Richelson, Towards Doubly Efficient Private Information Retrieval (TCC 2017), https://eprint.iacr.org/2017/568; Lin–Mook–Wichs, https://eprint.iacr.org/2025/552; CHR17 §4.2

import Definitions.hex_4b.hex_4d.Def_CityOLDC

namespace CityOLDC

/-- **Smoothness of the Reed–Muller LDC** (CHR17 §4.2, "`t`-smooth because of the
`t`-wise independence of degree `t` polynomials"): with distinct nonzero nodes, any at most
`t` points of a uniform degree-`≤ t` curve through `z` are independent and uniform. -/
theorem curve_smooth (F : Type) [Field F] [Fintype F] [DecidableEq F] (m d t D : ℕ)
    (pts : Fin (D + 1) → F) (hinj : Function.Injective pts) (hnz : ∀ l, pts l ≠ 0) :
    (rmLDC F m d t D pts).Smooth t := by
  sorry

end CityOLDC
