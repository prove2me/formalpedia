-- Prove2me | Theorems.hex_72.hex_25.Thm_LateralTheory_E_ChernCocycleFaceDegeneracyIdentities_f3s1
-- name    : LateralTheory.E.ChernCocycleFaceDegeneracyIdentities.f3s1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:45:51.107757+00:00
-- url     : https://prove2.me/theorems/722516a2-12e0-5ce5-b589-7f06c090cfd4
-- title:
--   Chern Cocycle Face Degeneracy Identities: f3s1
-- statement:
--   The Chern Cocycle Face Degeneracy Identities construction uses the f3s1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassCocycleThird.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassCocycleThird.lean#L62-L64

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

theorem LateralTheory.E.ChernCocycleFaceDegeneracyIdentities.f3s1 {E : Spc} {U : Scheme.{0}} (x : Sx E 3 U) : (x.face 3).sub 1 1 (by omega) = x.sub 1 1 (by omega) := by sorry
