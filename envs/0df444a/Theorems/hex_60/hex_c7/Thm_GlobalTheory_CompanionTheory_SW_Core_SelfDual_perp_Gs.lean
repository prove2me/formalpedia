-- Prove2me | Theorems.hex_60.hex_c7.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_perp_Gs
-- name    : GlobalTheory.CompanionTheory.SW.Core.SelfDual.perp_Gs
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:52:28.104934+00:00
-- url     : https://prove2.me/theorems/60c73b58-ea97-52e2-8400-863ece50f9da
-- title:
--   Self Dual: perp Gs
-- statement:
--   The Self Dual construction uses the perp Gs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/WeilRepresentationQuadraticDatum.lean#L99-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/WeilRepresentationQuadraticDatum.lean#L99-L120

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_99.hex_2a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacterStatement
import Definitions.hex_01.hex_40.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureLinearChangeStatement
import Definitions.hex_a4.hex_9d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesSelfDualStatement
import Definitions.hex_5b.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AnnihilatorOfAnnihilatorLeStatement
import Definitions.hex_7c.hex_67.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WeilRepresentationQuadraticDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.SelfDual
variable {F : Type} [Field F] [NumberField F] {ι : Type}
variable [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.SW.Core.SelfDual.perp_Gs (ψ : AddChar (A F) ℂ) (B g : Matrix ι ι F) (hg : (gᵀ * B).det ≠ 0) {S : Set (A F)}
    (h0 : (0 : A F) ∈ S) :
    perp (chiB ψ (Bf B)) (Gs g S) = Gs (gᵀ * B)⁻¹ (perp (fun x y => ψ (x * y)) S) := by sorry
