-- Prove2me | Theorems.hex_6f.hex_6e.Thm_SubtractionSolitonCore_evalPoly_mul
-- name    : SubtractionSolitonCore.evalPoly_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:51:54.30693+00:00
-- url     : https://prove2.me/theorems/6f6e9ad3-f1d9-5a63-a674-06ef9b2cb1ed
-- title:
--   Eval Poly mul (ARR-2026-3BW0CKW16W9KNB78)
-- statement:
--   Formalized theorem `SubtractionSolitonCore.evalPoly_mul` from **Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games** (`ARR-2026-3BW0CKW16W9KNB78`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SubtractionSolitonCore.lean` (`ARR-2026-3BW0CKW16W9KNB78`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games", AIRR.SCIENCE record ARR-2026-3BW0CKW16W9KNB78, https://airr.science/papers/ARR-2026-3BW0CKW16W9KNB78/ (DOI: 10.5281/zenodo.24641740) — src/lean/SubtractionSolitonCore.lean#L416-L422

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem SubtractionSolitonCore.evalPoly_mul (as bs : List Int) (t : Int) :
    evalPoly (polyMul as bs) t = evalPoly as t * evalPoly bs t := by sorry
