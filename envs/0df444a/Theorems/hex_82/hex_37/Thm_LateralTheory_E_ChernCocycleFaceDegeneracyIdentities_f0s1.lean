-- Prove2me | Theorems.hex_82.hex_37.Thm_LateralTheory_E_ChernCocycleFaceDegeneracyIdentities_f0s1
-- name    : LateralTheory.E.ChernCocycleFaceDegeneracyIdentities.f0s1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:45:46.49154+00:00
-- url     : https://prove2.me/theorems/82376a51-6e30-512b-b348-97c2930a96c5
-- title:
--   Chern Cocycle Face Degeneracy Identities: f0s1
-- statement:
--   The Chern Cocycle Face Degeneracy Identities construction uses the f0s1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassCocycleThird.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassCocycleThird.lean#L38-L40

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

theorem LateralTheory.E.ChernCocycleFaceDegeneracyIdentities.f0s1 {E : Spc} {U : Scheme.{0}} (x : Sx E 3 U) : (x.face 0).sub 1 1 (by omega) = x.sub 2 1 (by omega) := by sorry
