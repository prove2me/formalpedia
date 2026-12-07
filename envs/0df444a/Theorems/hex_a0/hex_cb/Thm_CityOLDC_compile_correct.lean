-- Prove2me | Theorems.hex_a0.hex_cb.Thm_CityOLDC_compile_correct
-- name    : CityOLDC.compile_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-05T02:35:54.418089+00:00
-- url     : https://prove2.me/theorems/a0cb4432-ecdf-50a2-9b72-9b76a8dae67d
-- title:
--   Correctness of the compiled SK-DEPIR
-- statement:
--   If $S$ is a correct OLDC and $E$ a correct SKE on its symbols, then $\mathrm{compile}(S,E)$ is a correct PDEPIR.
-- source:
--   Boyle–Ishai–Pass–Wootters, Can We Access a Database Both Locally and Privately? (TCC 2017), https://eprint.iacr.org/2017/567; Canetti–Holmgren–Richelson, Towards Doubly Efficient Private Information Retrieval (TCC 2017), https://eprint.iacr.org/2017/568; Lin–Mook–Wichs, https://eprint.iacr.org/2025/552; BIPW17 §5; CHR17 §4

import Definitions.hex_4b.hex_4d.Def_CityOLDC

namespace CityOLDC

/-- **Correctness of the compiled SK-DEPIR**: a correct OLDC with a correct encryption of
its codeword symbols is a correct passive-server SK-DEPIR. -/
theorem compile_correct (S : OLDC) (E : SKE S.Sym) (hS : S.Correct) (hE : E.Correct) :
    (compile S E).Correct := by
  sorry

end CityOLDC
