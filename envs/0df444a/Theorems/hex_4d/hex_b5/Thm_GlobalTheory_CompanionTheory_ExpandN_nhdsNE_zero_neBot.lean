-- Prove2me | Theorems.hex_4d.hex_b5.Thm_GlobalTheory_CompanionTheory_ExpandN_nhdsNE_zero_neBot
-- name    : GlobalTheory.CompanionTheory.ExpandN.nhdsNE_zero_neBot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:41:34.287205+00:00
-- url     : https://prove2.me/theorems/4db528d3-7c8b-5ea6-b464-b84a4bcab452
-- title:
--   Expand N: nhds NE zero ne Bot
-- statement:
--   The Expand N construction uses the nhds NE zero ne Bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StrictlyDominantContractsUnipotent.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StrictlyDominantContractsUnipotent.lean#L11-L19

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_f1.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrictlyDominantContractsUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc Topology Filter Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ExpandN
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.ExpandN.nhdsNE_zero_neBot : (𝓝[≠] (0 : k)).NeBot := by sorry
