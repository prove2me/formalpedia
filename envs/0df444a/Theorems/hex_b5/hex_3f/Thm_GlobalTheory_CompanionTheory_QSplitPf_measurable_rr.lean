-- Prove2me | Theorems.hex_b5.hex_3f.Thm_GlobalTheory_CompanionTheory_QSplitPf_measurable_rr
-- name    : GlobalTheory.CompanionTheory.QSplitPf.measurable_rr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:38:24.318545+00:00
-- url     : https://prove2.me/theorems/b53f255c-a647-5dc3-8421-be69004bc1a2
-- title:
--   QSplit Pf: measurable rr
-- statement:
--   The QSplit Pf construction uses the measurable rr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLocallyConstantOfRightInv.lean#L218-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsLocallyConstantOfRightInv.lean#L218-L219

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantOfRightInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.BCT PositivityTheory.Rg.BcB.G8
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QSplitPf
variable {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [SecondCountableTopology B]
  [MeasurableSpace B] [BorelSpace B]

theorem GlobalTheory.CompanionTheory.QSplitPf.measurable_rr (Γ' K : Subgroup B) (hKo : IsOpen (K : Set B)) : Measurable (rr Γ' K) := by sorry
