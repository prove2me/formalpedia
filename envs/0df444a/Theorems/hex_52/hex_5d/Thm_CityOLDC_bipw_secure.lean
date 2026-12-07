-- Prove2me | Theorems.hex_52.hex_5d.Thm_CityOLDC_bipw_secure
-- name    : CityOLDC.bipw_secure
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-05T02:35:52.032954+00:00
-- url     : https://prove2.me/theorems/525d7234-5d98-5b71-b8a7-8fa8598ead2c
-- title:
--   BIPW17 Prop. 4.3: Conjecture 4.2 implies the permuted Reed–Muller OLDC is secure
-- statement:
--   For every finite field $F$, naturals $m,d,e,D,B$ and every OLDC adversary $A$ (indices and positions in $F^m$, $q=D+1$),
--   $$\mathrm{Adv}^{\mathrm{oldc}}_{\mathrm{rmOLDC}(F,m,d,e,D),B}(A)\le\mathrm{advConj}_{m,e,D,B+1}(\mathrm{conjRed}_{B,0}(A))+\mathrm{advConj}_{m,e,D,B+1}(\mathrm{conjRed}_{B,1}(A)),$$
--   where $\mathrm{conjRed}_{B,c}$ is the fixed reduction that forwards the first $B$ phase-1 queries, asks $i_c$ for the challenge, and forwards everything afterwards.
-- source:
--   Boyle–Ishai–Pass–Wootters, Can We Access a Database Both Locally and Privately? (TCC 2017), https://eprint.iacr.org/2017/567; Canetti–Holmgren–Richelson, Towards Doubly Efficient Private Information Retrieval (TCC 2017), https://eprint.iacr.org/2017/568; Lin–Mook–Wichs, https://eprint.iacr.org/2025/552; BIPW17 Construction 4.1, Conjecture 4.2, Proposition 4.3

import Definitions.hex_4b.hex_4d.Def_CityOLDC

namespace CityOLDC

/-- **BIPW17 Proposition 4.3** (concrete form): the OLDC advantage of any adversary
against Construction 4.1 with oracle budget `B` is at most the sum of the advantages against
the Permuted Low-Degree Polynomials Conjecture 4.2 (budget `B + 1`) of the two fixed
reductions `conjRed … false A` and `conjRed … true A`. -/
theorem bipw_secure (F : Type) [Field F] [Fintype F] [DecidableEq F] (m d e D B : ℕ)
    (A : OLDCAdv (Fin m → F) (Fin m → F) (D + 1)) :
    advOLDC (rmOLDC F m d e D) B A ≤
      advConj F m e D (B + 1) (conjRed F m D B false A) +
        advConj F m e D (B + 1) (conjRed F m D B true A) := by
  sorry

end CityOLDC
