-- Prove2me | Theorems.hex_b9.hex_90.Thm_GlobalTheory_CompanionTheory_CompIsoProof_continuous_pInf
-- name    : GlobalTheory.CompanionTheory.CompIsoProof.continuous_pInf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:38:49.538567+00:00
-- url     : https://prove2.me/theorems/b9901679-4d18-5e58-9520-88755d9479b8
-- title:
--   Comp Iso Proof: continuous p Inf
-- statement:
--   The Comp Iso Proof construction uses the continuous p Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCoordinate.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCoordinate.lean#L64-L67

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_5e.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCoordinate
import Theorems.hex_c1.hex_bf.Thm_GlobalTheory_CuspRep_ContAut_continuous_pInf
import Theorems.hex_f2.hex_74.Thm_GlobalTheory_CuspRep_RankOne_continuous_pInf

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

theorem GlobalTheory.CompanionTheory.CompIsoProof.continuous_pInf : Continuous (pInf E) := by sorry
