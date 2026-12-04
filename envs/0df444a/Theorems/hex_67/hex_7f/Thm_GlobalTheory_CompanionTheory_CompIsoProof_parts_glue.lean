-- Prove2me | Theorems.hex_67.hex_7f.Thm_GlobalTheory_CompanionTheory_CompIsoProof_parts_glue
-- name    : GlobalTheory.CompanionTheory.CompIsoProof.parts_glue
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:37:51.649141+00:00
-- url     : https://prove2.me/theorems/677fec28-9bf5-558b-87af-1649e1cd5f45
-- title:
--   Comp Iso Proof: parts glue
-- statement:
--   The Comp Iso Proof construction uses the parts glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCoordinate.lean#L92-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCoordinate.lean#L92-L97

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_5e.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCoordinate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CompIsoProof
variable {E : Type} [Field E] {a : ℕ}
variable [NumberField E]
variable [IsTotallyComplex E]

theorem GlobalTheory.CompanionTheory.CompIsoProof.parts_glue (p : (InfinitePlace E → GL (Fin a) ℂ) × GL (Fin a) (Af E)) : parts (glue p) = p := by sorry
