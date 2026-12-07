-- Prove2me | Theorems.hex_9f.hex_e9.Thm_GlobalTheory_CompanionTheory_GrowthEntries_norm_entry_le_toL
-- name    : GlobalTheory.CompanionTheory.GrowthEntries.norm_entry_le_toL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:21:55.145755+00:00
-- url     : https://prove2.me/theorems/9fe99d22-b1d9-5fbd-8e27-229afa722e1e
-- title:
--   Growth Entries: norm entry le to L
-- statement:
--   The Growth Entries construction uses the norm entry le to L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactConjugateRationalEntriesBounded.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactConjugateRationalEntriesBounded.lean#L23-L26

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_16.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmMemArchSmooth
import Definitions.hex_d1.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenLevel
import Definitions.hex_0f.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGrowthUniform
import Definitions.hex_d3.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactConjugateRationalEntriesBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GroundTheory.Automorphic
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrowthEntries
open GlobalTheory.CompanionTheory.BoxBound
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CompanionTheory.GrowthEntries.norm_entry_le_toL (A : Matrix (Fin a) (Fin a) (Cinf E)) (i j : Fin a) (w : InfinitePlace E) :
    ‖A i j w‖ ≤ ‖toL A‖ := by sorry
