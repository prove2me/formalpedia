-- Prove2me | Theorems.hex_a3.hex_c2.Thm_PositivityTheory_Rg_BcB_CG_ReproA_hasCompactSupport_prod
-- name    : PositivityTheory.Rg.BcB.CG.ReproA.hasCompactSupport_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:07:43.737629+00:00
-- url     : https://prove2.me/theorems/a3c272be-508b-5944-9714-f1fcc3aaaf4f
-- title:
--   Repro A: has Compact Support prod
-- statement:
--   The Repro A construction uses the has Compact Support prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PReproA.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PReproA.lean#L17-L22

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

theorem PositivityTheory.Rg.BcB.CG.ReproA.hasCompactSupport_prod {ι : Type} [Fintype ι] (a : ι → G → ℂ) (ha' : ∀ i, HasCompactSupport (a i))
    (f : (ι → G) → ℂ) : HasCompactSupport fun y : ι → G => (∏ i, a i (y i)) * f y := by sorry
