-- Prove2me | Theorems.hex_51.hex_b7.Thm_GlobalTheory_CompanionTheory_SW_Core_SelfDual_LL_good
-- name    : GlobalTheory.CompanionTheory.SW.Core.SelfDual.LL_good
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:52:20.419671+00:00
-- url     : https://prove2.me/theorems/51b76200-8c30-5b24-bc35-a201dd6fa54c
-- title:
--   Self Dual: LL good
-- statement:
--   The Self Dual construction uses the LL good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/WeilRepresentationQuadraticDatum.lean#L247-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/WeilRepresentationQuadraticDatum.lean#L247-L293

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
variable [MeasurableSpace (A F)] [BorelSpace (A F)]

theorem GlobalTheory.CompanionTheory.SW.Core.SelfDual.LL_good (lf : Measure (A F)) (hlf : lf.IsAddHaarMeasure) (h1 : lf (Oh F) = 1)
    (ψ : AddChar (A F) ℂ) {B : Matrix ι ι F} (hS : B.IsSymm) (hB : B.det ≠ 0)
    (hOc : IsCompact (Oh F)) (hOo : IsOpen (Oh F))
    (hPc : IsCompact (perp (fun x y => ψ (x * y)) (Oh F)))
    (hPo : IsOpen (perp (fun x y => ψ (x * y)) (Oh F)))
    (hPP : perp (fun x y => ψ (x * y)) (perp (fun x y => ψ (x * y)) (Oh F)) ⊆ Oh F)
    (hP : ENNReal.ofReal (kap F) *
      (ENNReal.ofReal (kap F) * lf (perp (fun x y => ψ (x * y)) (Oh F))) = 1)
    {c : F} (hc : c ≠ 0) :
    IsCompact (LL ι c : Set (ι → A F)) ∧ IsOpen (LL ι c : Set (ι → A F)) ∧
      IsCompact (perp (chiB ψ (Bf B)) (LL ι c : Set (ι → A F))) ∧
      IsOpen (perp (chiB ψ (Bf B)) (LL ι c : Set (ι → A F))) ∧
      perp (chiB ψ (Bf B)) (perp (chiB ψ (Bf B)) (LL ι c : Set (ι → A F))) ⊆ LL ι c ∧
      muF B lf (LL ι c : Set (ι → A F)) *
        muF B lf (perp (chiB ψ (Bf B)) (LL ι c : Set (ι → A F))) = 1 := by sorry
