-- Prove2me | Theorems.hex_d7.hex_6e.Thm_Formalism_CountingSumsFrames_Har4_gaussProj_of
-- name    : Formalism.CountingSumsFrames.Har4.gaussProj_of
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:37:59.544395+00:00
-- url     : https://prove2.me/theorems/d76ebbf2-f7e3-403d-9811-b4b08dd7776a
-- title:
--   Har4: gauss Proj of
-- statement:
--   The Har4 construction uses the gauss Proj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PolynomialDimension/MultinomialDepth/SqrtFockGaussLatticeComparisonHolds.lean#L709-L717
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PolynomialDimension/MultinomialDepth/SqrtFockGaussLatticeComparisonHolds.lean#L709-L717

import Definitions.hex_41.hex_30.Def_Formalism_PolynomialDimension_StatementHar
import Definitions.hex_56.hex_78.Def_Formalism_PolynomialDimension_MultinomialDepth_HarmonicDecompositionHolds
import Definitions.hex_d5.hex_17.Def_Formalism_PolynomialDimension_MultinomialDepth_DiagLaplacianDivPowMemSqrtFockLattice
import Definitions.hex_36.hex_75.Def_Formalism_PolynomialDimension_MultinomialDepth_SqrtFockGaussLatticeComparisonHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
open Formalism Formalism.CountingSumsFrames
open Formalism.CountingSumsFrames.Har4

theorem Formalism.CountingSumsFrames.Har4.gaussProj_of (H : FockProj) : GaussProj := by sorry
