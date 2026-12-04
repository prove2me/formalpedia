-- Prove2me | Theorems.hex_83.hex_ef.Thm_PositivityTheory_Rg_BcB_E_E3_asm_subset_hull
-- name    : PositivityTheory.Rg.BcB.E.E3.asm.subset_hull
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:41:27.694859+00:00
-- url     : https://prove2.me/theorems/83ef43a5-3e58-59cc-8d1f-00c897cd38b8
-- title:
--   asm: subset hull
-- statement:
--   The asm construction uses the subset hull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/StableEigenspaces/StableHulls/IsStableHull.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/StableEigenspaces/StableHulls/IsStableHull.lean#L14-L15

import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_e7.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_StableHulls_IsStableHull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E.E3 PositivityTheory.Rg.BcB.E.E3.asm
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem PositivityTheory.Rg.BcB.E.E3.asm.subset_hull {N : ℕ} (S : Set (Sm E N)) : S ⊆ (hull S : Set (Sm E N)) := by sorry
