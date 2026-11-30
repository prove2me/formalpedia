-- Prove2me | Theorems.hex_c9.hex_08.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_lemma_4_3_symmetry
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.lemma_4_3_symmetry
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:57:04.864663+00:00
-- url     : https://prove2.me/theorems/c908d6b5-5356-4d07-aa52-15eb92e236ca
-- title:
--   Symmetries preserve the absence of KKT points (FGHS22 Lemma 4.3)
-- statement:
--   Bicubic interpolation commutes with three transformations of a small square:
--
--   1. reflection in the axis $y=1/2$;
--   2. reflection in the diagonal $y=x$;
--   3. negation of all values and arrows.
--
--   In each case the interpolant of the transformed square is the transformed interpolant. Consequently, if a square has no $0.01$-stationary point, then neither does its image under each of the three transformations.
--
--   This is the symmetry reduction in the proof of Lemma 4.3. It lets the four canonical groups cover every square of the construction up to rotation, reflection and negation.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, proof of Lemma 4.3 (p.43–44, the three basic transformations)

import Mathlib
import Definitions.hex_d9.hex_2e.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Bicubic

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

theorem lemma_4_3_symmetry (s : Sq) (h : s.Good) : s.reflY.Good ∧ s.swap.Good ∧ s.neg.Good := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS22
