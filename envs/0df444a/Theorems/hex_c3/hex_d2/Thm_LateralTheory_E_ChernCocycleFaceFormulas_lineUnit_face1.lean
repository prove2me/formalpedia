-- Prove2me | Theorems.hex_c3.hex_d2.Thm_LateralTheory_E_ChernCocycleFaceFormulas_lineUnit_face1
-- name    : LateralTheory.E.ChernCocycleFaceFormulas.lineUnit_face1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:54:14.646822+00:00
-- url     : https://prove2.me/theorems/c3d2c5c8-0d02-5c7e-9400-732b1ba528b6
-- title:
--   Chern Cocycle Face Formulas: line Unit face1
-- statement:
--   The Chern Cocycle Face Formulas construction uses the line Unit face1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassCocycleSecond.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassCocycleSecond.lean#L36-L41

import Definitions.hex_89.hex_cc.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassEvaluation
import Definitions.hex_31.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassCocycleSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ChernCocycleFaceFormulas

theorem LateralTheory.E.ChernCocycleFaceFormulas.lineUnit_face1 {E : Spc} (L : E ⟶ ofCat (glCat 1)) {U : Scheme.{0}} (x : Sx E 2 U) :
    lineUnit L (x.face 1) = lineUnit L (x.sub 0 1 (by omega)) * lineUnit L (x.sub 1 1 (by omega)) := by sorry
