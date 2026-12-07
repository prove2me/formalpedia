-- Prove2me | Theorems.hex_aa.hex_68.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WIdeal_proof_86c31c8b2c80
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WIdeal_proof_86c31c8b2c80
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:13:20.072711+00:00
-- url     : https://prove2.me/theorems/aa689afe-4e18-565c-8fdc-76c5fd22d784
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg WIdeal proof 86c31c8b2c80: P2 M Ground Theory Heights  Heights Chowla Selberg WIdeal proof 86c31c8b2c80
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg WIdeal proof 86c31c8b2c80 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg WIdeal proof 86c31c8b2c80 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWIdeal.lean#L191-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWIdeal.lean#L191-L221

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_4c.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealField
import Definitions.hex_51.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealPrimes
import Definitions.hex_37.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealPrincipal
import Definitions.hex_38.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdeal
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
variable {K : Type} [Field K] [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WIdeal_proof_86c31c8b2c80 [Algebra.IsQuadraticExtension ℚ K] (S : PrimeDiscriminant K)
    (hC : WCocycle.Statement S) (hU : WUnitOffPrime.Statement S) : WIdeal.Statement S := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«WIdeal».«proof» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WIdeal_proof_86c31c8b2c80
