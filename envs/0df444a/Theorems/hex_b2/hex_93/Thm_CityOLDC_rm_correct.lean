-- Prove2me | Theorems.hex_b2.hex_93.Thm_CityOLDC_rm_correct
-- name    : CityOLDC.rm_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-05T02:35:53.989119+00:00
-- url     : https://prove2.me/theorems/b2935fee-b774-5c43-af4c-4468fd33819c
-- title:
--   Correctness of the permuted Reed–Muller OLDC
-- statement:
--   For every finite field $F$ and $m,d,e,D$ with $de\le D$, $\mathrm{rmOLDC}(F,m,d,e,D)$ is perfectly correct.
-- source:
--   Boyle–Ishai–Pass–Wootters, Can We Access a Database Both Locally and Privately? (TCC 2017), https://eprint.iacr.org/2017/567; Canetti–Holmgren–Richelson, Towards Doubly Efficient Private Information Retrieval (TCC 2017), https://eprint.iacr.org/2017/568; Lin–Mook–Wichs, https://eprint.iacr.org/2025/552; BIPW17 Construction 4.1

import Definitions.hex_4b.hex_4d.Def_CityOLDC

namespace CityOLDC

/-- **Correctness of the permuted Reed–Muller OLDC** (BIPW17 Construction 4.1): with
`D + 1` curve points, `D ≥ d e`, decoding always returns `P(a)`. -/
theorem rm_correct (F : Type) [Field F] [Fintype F] [DecidableEq F] (m d e D : ℕ)
    (hD : d * e ≤ D) : (rmOLDC F m d e D).Correct := by
  sorry

end CityOLDC
