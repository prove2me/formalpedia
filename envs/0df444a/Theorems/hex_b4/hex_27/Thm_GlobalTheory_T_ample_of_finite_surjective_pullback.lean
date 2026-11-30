-- Prove2me | Theorems.hex_b4.hex_27.Thm_GlobalTheory_T_ample_of_finite_surjective_pullback
-- name    : GlobalTheory.T.ample_of_finite_surjective_pullback
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:03:40.244545+00:00
-- url     : https://prove2.me/theorems/b4270b68-cd35-55b1-b07a-2976c6560eae
-- title:
--   T: ample of finite surjective pullback
-- statement:
--   The T construction uses the ample of finite surjective pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AmpleOfFiniteSurjectivePullbackStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AmpleOfFiniteSurjectivePullbackStatement.lean#L8-L10

import Mathlib
import Definitions.hex_e6.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmpleOfFiniteSurjectivePullback
import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_78.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmpleOfFiniteSurjectivePullbackStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ample_of_finite_surjective_pullback : ∀ (X X' : Scheme.{0}) (f : X' ⟶ X), AlgebraicGeometry.IsNoetherian X → ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme X →
    IsFinite f → Function.Surjective f → ∀ L : ReciprocityTheory.ChartRestriction.G.Semi.LB X, L.IsLB → GlobalTheory.IsAmpleLB (L.pull f) → GlobalTheory.IsAmpleLB L := by sorry
