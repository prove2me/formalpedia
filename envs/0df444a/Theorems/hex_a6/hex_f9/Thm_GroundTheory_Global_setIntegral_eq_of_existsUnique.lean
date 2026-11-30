-- Prove2me | Theorems.hex_a6.hex_f9.Thm_GroundTheory_Global_setIntegral_eq_of_existsUnique
-- name    : GroundTheory.Global.setIntegral_eq_of_existsUnique
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:53:50.503046+00:00
-- url     : https://prove2.me/theorems/a6f9b9a3-14a3-5b41-bc53-7377049ffb11
-- title:
--   Global: set Integral eq of exists Unique
-- statement:
--   The Global construction uses the set Integral eq of exists Unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateTheta.lean#L75-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateTheta.lean#L75-L84

import Mathlib
import Definitions.hex_3c.hex_7b.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaSplit
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_54.hex_8d.Def_GroundTheory_GlobalFields_TateThesis_TateTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup

theorem GroundTheory.Global.setIntegral_eq_of_existsUnique {S : Set (normOneSubgroup K)} (hS : MeasurableSet S)
    (hSu : ∀ u, ∃! ξ : Kˣ, u * diagonalToNormOne K ξ ∈ S) {h : normOneSubgroup K → ℂ}
    (hh : ∀ (ξ : Kˣ) (u : normOneSubgroup K), h (u * diagonalToNormOne K ξ) = h u) :
    ∫ u in S, h u ∂normOneMeasure K = ∫ u in normOneFundamentalDomain K, h u ∂normOneMeasure K := by sorry
