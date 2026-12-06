-- Prove2me | Theorems.hex_90.hex_5c.Thm_PositivityTheory_Rg_BcB_CG_ReproA_integral_fin_repro
-- name    : PositivityTheory.Rg.BcB.CG.ReproA.integral_fin_repro
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:08:12.260124+00:00
-- url     : https://prove2.me/theorems/905c4ff4-87e2-5861-992e-5131151c7691
-- title:
--   Repro A: integral fin repro
-- statement:
--   The Repro A construction uses the integral fin repro property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PReproA.lean#L44-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PReproA.lean#L44-L96

import Definitions.hex_13.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSplit
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_c9.hex_16.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PReproA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField GlobalTheory.CuspRep
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.ReproA
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [μ.IsHaarMeasure]

theorem PositivityTheory.Rg.BcB.CG.ReproA.integral_fin_repro : ∀ (n : ℕ) (a : Fin n → G → ℂ), (∀ i, Continuous (a i)) → (∀ i, HasCompactSupport (a i)) →
    ∀ (f : (Fin n → G) → ℂ), Continuous f → ∀ (s : Fin n → ℂ),
    (∀ i y, ∫ t, a i t * f (y * Pi.mulSingle i t) ∂μ = s i * f y) →
    ∫ y, (∏ i, a i (y i)) * f y ∂(Measure.pi fun _ => μ) = (∏ i, s i) * f 1
  := by sorry
