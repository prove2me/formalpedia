-- Prove2me | Theorems.hex_61.hex_b7.Thm_GlobalTheory_CompanionTheory_EGlue_LimT_emb_refl
-- name    : GlobalTheory.CompanionTheory.EGlue.LimT.emb_refl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:17:38.736238+00:00
-- url     : https://prove2.me/theorems/61b73cca-127e-5ef8-808a-9c8e9f6382f7
-- title:
--   Lim T: emb refl
-- statement:
--   The Lim T construction uses the emb refl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LimitTrees.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LimitTrees.lean#L46-L47

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_1f.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitTrees
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.EGlue
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue GlobalTheory.CompanionTheory.EGlue.LimT
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.EGlue.LimT.emb_refl {N : ℕ} (V : Submodule ℂ (Sm E N)) : Emb V (· ∈ V) := by sorry
