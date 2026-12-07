-- Prove2me | Theorems.hex_57.hex_1e.Thm_CityOLDC_hpn_depir
-- name    : CityOLDC.hpn_depir
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-05T02:35:54.651501+00:00
-- url     : https://prove2.me/theorems/571ef86c-be6c-5d16-8fbc-1a689c37cc32
-- title:
--   CHR17 Claim 5: static HPN implies adaptive security of the HPN scheme
-- statement:
--   For every finite field $F$, naturals $m,e,k,r,q,w$, nodes $\mathrm{pts}\in F^k$, database polynomial $P$ and adversary $A$ making at most $q$ queries,
--   $$\mathrm{advHPNScheme}_{m,e,k,r,q}(\mathrm{pts},P;A)\le\mathrm{advHPN}_{m,e,k,r,qw}(\mathrm{pts};\mathrm{hpnRed}_{q,w}(A))+2q\,(1-|F|^{-m})^{w}.$$
-- source:
--   Boyle–Ishai–Pass–Wootters, Can We Access a Database Both Locally and Privately? (TCC 2017), https://eprint.iacr.org/2017/567; Canetti–Holmgren–Richelson, Towards Doubly Efficient Private Information Retrieval (TCC 2017), https://eprint.iacr.org/2017/568; Lin–Mook–Wichs, https://eprint.iacr.org/2025/552; CHR17 §5, Claim 5

import Definitions.hex_4b.hex_4d.Def_CityOLDC

namespace CityOLDC

/-- **CHR17 Claim 5** (concrete form): static decisional HPN implies security of the HPN
scheme against adaptive adversaries. For any database polynomial `P` and any adversary
making at most `q` queries, the advantage is at most the static HPN advantage of the fixed
reduction `hpnRed q w A` (which uses `q w` samples) plus `2 q (1 - 1/|F|ᵐ)^w`. -/
theorem hpn_depir (F : Type) [Field F] [Fintype F] [DecidableEq F] (m e k r q w : ℕ)
    (pts : Fin k → F) (P : MvPolynomial (Fin m) F) (A : HPNSchemeAdv F m k) :
    advHPNScheme F m e k r q pts P A ≤
      advHPN F m e k r (q * w) pts (hpnRed F q w A) +
        2 * q * (1 - 1 / (Fintype.card F : ℝ) ^ m) ^ w := by
  sorry

end CityOLDC
