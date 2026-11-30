-- Prove2me | Theorems.hex_d4.hex_70.Thm_GlobalTheory_CompanionTheory_QuotStageInt_stage_normaliser
-- name    : GlobalTheory.CompanionTheory.QuotStageInt.stage_normaliser
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:08:37.785137+00:00
-- url     : https://prove2.me/theorems/d470810f-a80b-5b08-8758-820a5e1970fa
-- title:
--   Quot Stage Int: stage normaliser
-- statement:
--   The Quot Stage Int construction uses the stage normaliser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnormOfRealToRealLe.lean#L176-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnormOfRealToRealLe.lean#L176-L213

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_b7.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnormOfRealToRealLe
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotStageInt
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {T : Subgroup G} {μT : Measure T} [μT.IsMulLeftInvariant] [SFinite μT] [μT.IsInvInvariant]

theorem GlobalTheory.CompanionTheory.QuotStageInt.stage_normaliser (Γ₀ : Subgroup T) [Countable Γ₀]
    [MeasurableSingletonClass (Γ₀.map T.subtype)] {D : Set T} (hDm : MeasurableSet D)
    (hD : ∀ t : T, ∃! h : Γ₀, (h : T) * t ∈ D) {σ : G → ℝ≥0∞} (hσ : IsQuotNormaliser T μT σ) :
    IsQuotNormaliser (Γ₀.map T.subtype) Measure.count
      (fun x => ∫⁻ t in D, σ (((t⁻¹ : T) : G) * x) ∂μT) := by sorry
