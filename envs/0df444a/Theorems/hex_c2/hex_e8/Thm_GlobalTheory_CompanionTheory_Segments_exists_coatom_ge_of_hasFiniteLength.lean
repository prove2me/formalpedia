-- Prove2me | Theorems.hex_c2.hex_e8.Thm_GlobalTheory_CompanionTheory_Segments_exists_coatom_ge_of_hasFiniteLength
-- name    : GlobalTheory.CompanionTheory.Segments.exists_coatom_ge_of_hasFiniteLength
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:23:48.503134+00:00
-- url     : https://prove2.me/theorems/c2e837f9-2415-56a2-93ac-ef65e82b2e73
-- title:
--   Segments: exists coatom ge of has Finite Length
-- statement:
--   The Segments construction uses the exists coatom ge of has Finite Length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CosocleSurjectionFactor.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CosocleSurjectionFactor.lean#L9-L18

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_9e.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosocleSurjectionFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Segments

theorem GlobalTheory.CompanionTheory.Segments.exists_coatom_ge_of_hasFiniteLength {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {P : Representation ℂ G V} (hfl : HasFiniteLength P) (S : Subrepresentation P) (hS : S ≠ ⊤) :
    ∃ C : Subrepresentation P, IsCoatom C ∧ S ≤ C := by sorry
