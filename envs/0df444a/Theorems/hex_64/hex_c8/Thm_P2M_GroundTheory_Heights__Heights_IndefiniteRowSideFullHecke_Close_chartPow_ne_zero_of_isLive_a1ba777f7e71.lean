-- Prove2me | Theorems.hex_64.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_chartPow_ne_zero_of_isLive_a1ba777f7e71
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_chartPow_ne_zero_of_isLive_a1ba777f7e71
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:31:03.858901+00:00
-- url     : https://prove2.me/theorems/64c85105-5d8d-4b87-b4f3-f0912e10e3a5
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close chart Pow ne zero of is Live a1ba777f7e71: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close chart Pow n
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close chart Pow ne zero of is Live a1ba777f7e71 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close chart Pow ne zero of is Live a1ba777f7e71 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ChartRingDescriptionAltHolds.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ChartRingDescriptionAltHolds.lean#L25-L27

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_c0.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ChartPowNeZero
import Definitions.hex_87.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ChartRingDescriptionAltHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (chartRingZ)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_chartPow_ne_zero_of_isLive_a1ba777f7e71 {P : ArithVariety n} {c : (k : ι) → Fin (n k + 1)}
    (hc : IsLive P c) (a : ι → ℤ) : chartPow P c a ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«chartPow_ne_zero_of_isLive» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_chartPow_ne_zero_of_isLive_a1ba777f7e71
