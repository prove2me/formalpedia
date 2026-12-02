-- Prove2me | Theorems.hex_64.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Adapted_facts
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Adapted.facts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T17:30:04.237863+00:00
-- url     : https://prove2.me/theorems/64fcb9a1-8cd3-572e-a69d-cd6647887b37
-- title:
--   Adapted: facts
-- statement:
--   The Adapted construction uses the facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AdaptedFrameInverseProperties.lean#L15-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AdaptedFrameInverseProperties.lean#L15-L89

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_44.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameInverseProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Adapted
variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Adapted.facts (eqv : n ≃ m) (I : Matrix m m ℂ) (hI : I * I = 1) (G : Matrix n n ℂ) (e : ℂ) (he : e * e = 1)
    (A : Matrix n m ℂ) (hA : Aᴴ * (e • G) * A = I) (c : Matrix m n ℂ) (hc : c = I * Aᴴ * (e • G)) :
    c * A = 1 ∧ A * c = 1 ∧ (cᴴ * c).PosDef ∧ (cᴴ * c) * G⁻¹ * (cᴴ * c) = G ∧
    (∀ a ai : Matrix n n ℂ, a * ai = 1 → aᴴ * G * a = G →
      (a * A)ᴴ * (e • G) * (a * A) = I ∧ I * (a * A)ᴴ * (e • G) = c * ai ∧
      (c * (a * A))ᴴ * I * (c * (a * A)) = I ∧
      ((c * (a * A))ᴴ * (c * (a * A)) = 1 ↔ aᴴ * (cᴴ * c) * a = cᴴ * c)) ∧
    ∀ A' : Matrix n m ℂ, A'ᴴ * (e • G) * A' = I → (A' * c)ᴴ * G * (A' * c) = G := by sorry
