-- Prove2me | Theorems.hex_b5.hex_1b.Thm_LateralTheory_E_ChernCocycleFaceDegeneracyIdentities_f1s1
-- name    : LateralTheory.E.ChernCocycleFaceDegeneracyIdentities.f1s1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:45:41.013288+00:00
-- url     : https://prove2.me/theorems/b51bb708-4ed1-5c66-9e43-cab54c2605d3
-- title:
--   Chern Cocycle Face Degeneracy Identities: f1s1
-- statement:
--   The Chern Cocycle Face Degeneracy Identities construction uses the f1s1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassCocycleThird.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassCocycleThird.lean#L42-L44

import Definitions.hex_89.hex_cc.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassEvaluation
import Definitions.hex_60.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassCocycleThird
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
open LateralTheory LateralTheory.E LateralTheory.E.ChernCocycleFaceDegeneracyIdentities

theorem LateralTheory.E.ChernCocycleFaceDegeneracyIdentities.f1s1 {E : Spc} {U : Scheme.{0}} (x : Sx E 3 U) : (x.face 1).sub 1 1 (by omega) = x.sub 2 1 (by omega) := by sorry
