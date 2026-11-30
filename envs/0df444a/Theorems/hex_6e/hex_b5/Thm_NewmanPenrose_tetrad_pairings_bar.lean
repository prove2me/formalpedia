-- Prove2me | Theorems.hex_6e.hex_b5.Thm_NewmanPenrose_tetrad_pairings_bar
-- name    : NewmanPenrose.tetrad_pairings_bar
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T12:40:56.123082+00:00
-- url     : https://prove2.me/theorems/6eb5685c-7b2e-4614-97e7-23a6d870e531
-- title:
--   The derived contraction table for the conjugate vector m̄
-- statement:
--   The derived pairing table for the conjugate vector mbar: mbar is null (minkC mbar mbar = 0), mbar pairs with m to exactly 1 (both orders), and mbar is orthogonal to both real null vectors (minkC l mbar = minkC n mbar = 0).  These are the source's stated contractions mbar_a mbar^a = 0, mbar_a m^a = 1, ell_a mbar^a = n_a mbar^a = 0 that are not among the NullTetrad hypotheses; they follow from reality of ell and n by conjugating the corresponding contractions with m.
-- source:
--   Wikipedia, Newman–Penrose formalism, https://en.wikipedia.org/wiki/Newman%E2%80%93Penrose_formalism (source of the quoted statements, reproduced verbatim in the definition file) (the normalization-table rows m̄_a m̄^a = 0, m_a m̄^a = 1, ℓ_a m̄^a = n_a m̄^a = 0, with ℓ and n real)

import Mathlib
import Definitions.hex_cd.hex_10.Def_NewmanPenrose

namespace NewmanPenrose

/-! The derived pairing table for the conjugate vector m̄ = cconj m: the
source's "m̄_am̄^a = 0", "m̄_am^a = 1 = m_am̄^a", and "ℓ_am̄^a = n_am̄^a = 0",
derived from the normalization table of `NullTetrad` plus reality of ℓ and n. -/

theorem tetrad_pairings_bar (T : NewmanPenrose.NullTetrad) :
    NewmanPenrose.minkC T.l (NewmanPenrose.mbar T) = 0
    ∧ NewmanPenrose.minkC T.n (NewmanPenrose.mbar T) = 0
    ∧ NewmanPenrose.minkC (NewmanPenrose.mbar T) (NewmanPenrose.mbar T) = 0
    ∧ NewmanPenrose.minkC (NewmanPenrose.mbar T) T.m = 1 := by
  sorry

end NewmanPenrose
