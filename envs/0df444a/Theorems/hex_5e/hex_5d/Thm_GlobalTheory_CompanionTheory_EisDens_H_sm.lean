-- Prove2me | Theorems.hex_5e.hex_5d.Thm_GlobalTheory_CompanionTheory_EisDens_H_sm
-- name    : GlobalTheory.CompanionTheory.EisDens.H_sm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:07:21.209043+00:00
-- url     : https://prove2.me/theorems/5e5dfe9f-725b-5e43-9f3c-fdbefdbf9cf9
-- title:
--   Eis Dens: H sm
-- statement:
--   The Eis Dens construction uses the H sm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralLeOfMinor.lean#L192-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralLeOfMinor.lean#L192-L205

import Mathlib
import Definitions.hex_99.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EmDefs
import Definitions.hex_2a.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralLeOfMinor
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisDens
variable {X N : Type} [MeasurableSpace X] [MeasurableSpace N] {lam : Measure N} [SFinite lam]
  {k : N → X → ℂ}

theorem GlobalTheory.CompanionTheory.EisDens.H_sm (g : N → ℂ) (hg : Integrable g lam) (hk : Measurable (Function.uncurry k)) :
    StronglyMeasurable (fun z => ∫ x, g x * k x z ∂lam) := by sorry
