-- Prove2me | Theorems.hex_ba.hex_e2.Thm_CityOLDC_hpn_correct
-- name    : CityOLDC.hpn_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-05T02:35:54.470806+00:00
-- url     : https://prove2.me/theorems/bae294ed-0194-5d95-bc75-4582b01d5159
-- title:
--   Correctness of the HPN scheme
-- statement:
--   If $P$ has total degree $\le d$, $de\le D_d<r=|T|$ and the nodes are distinct, then for all permutations $\pi,\tau$, every $z$ and all coins (including the noise), decoding the database rows read by a query for $z$ returns $\mathrm{some}(P(z))$.
-- source:
--   Boyle–Ishai–Pass–Wootters, Can We Access a Database Both Locally and Privately? (TCC 2017), https://eprint.iacr.org/2017/567; Canetti–Holmgren–Richelson, Towards Doubly Efficient Private Information Retrieval (TCC 2017), https://eprint.iacr.org/2017/568; Lin–Mook–Wichs, https://eprint.iacr.org/2025/552; CHR17 §5.1

import Definitions.hex_4b.hex_4d.Def_CityOLDC

namespace CityOLDC

/-- **Correctness of the HPN scheme** (CHR17 §5.1). If `P` has total degree `≤ d`, curves
have degree `≤ e`, `d e ≤ Dd < r = |T|` and the nodes are distinct, then decoding the rows
read by a query for `z` returns `P(z)`, whatever the noise. -/
theorem hpn_correct (F : Type) [Field F] [Fintype F] [DecidableEq F] (m d e k r Dd : ℕ)
    (pts : Fin k → F) (hinj : Function.Injective pts) (P : MvPolynomial (Fin m) F)
    (hP : P.totalDegree ≤ d) (hdeg : d * e ≤ Dd) (hr : Dd < r)
    (π : Equiv.Perm (Fin m → F)) (τ : Equiv.Perm ((Fin m → F) × F)) (T : TSet k r)
    (z : Fin m → F) (c : HPNCoins F m e k) :
    hpnDec F pts τ T.1 Dd (fun l => hpnDB F π τ P (hpnSample F pts π T.1 z c l)) =
      some (MvPolynomial.eval z P) := by
  sorry

end CityOLDC
