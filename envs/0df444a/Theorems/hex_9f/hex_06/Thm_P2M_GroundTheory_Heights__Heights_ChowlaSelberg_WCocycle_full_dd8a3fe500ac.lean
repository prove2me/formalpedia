-- Prove2me | Theorems.hex_9f.hex_06.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WCocycle_full_dd8a3fe500ac
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WCocycle_full_dd8a3fe500ac
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:17.128812+00:00
-- url     : https://prove2.me/theorems/9f064787-a6db-52ed-a1ba-5c26b30e027f
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg WCocycle full dd8a3fe500ac: P2 M Ground Theory Heights  Heights Chowla Selberg WCocycle full dd8a3fe500ac
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg WCocycle full dd8a3fe500ac construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg WCocycle full dd8a3fe500ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/WCocycleFull.lean#L60-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/WCocycleFull.lean#L60-L69

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_df.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PeriodLatticeIdeal
import Definitions.hex_79.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_WCocycleFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
open GroundTheory.Heights₂.Heights.ChowlaSelberg.WCocycle

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WCocycle_full_dd8a3fe500ac (S : PrimeDiscriminant K) : WCocycle.Statement S := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«WCocycle».«full» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WCocycle_full_dd8a3fe500ac
