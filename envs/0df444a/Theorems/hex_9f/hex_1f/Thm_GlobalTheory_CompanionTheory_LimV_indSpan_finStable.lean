-- Prove2me | Theorems.hex_9f.hex_1f.Thm_GlobalTheory_CompanionTheory_LimV_indSpan_finStable
-- name    : GlobalTheory.CompanionTheory.LimV.indSpan_finStable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:43:48.737705+00:00
-- url     : https://prove2.me/theorems/9f1fca66-6b00-54ca-97ba-42557c908801
-- title:
--   Lim V: ind Span fin Stable
-- statement:
--   The Lim V construction uses the ind Span fin Stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinStableInducedSpan.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinStableInducedSpan.lean#L25-L34

import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Definitions.hex_a0.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStableInducedSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LimV
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}

theorem GlobalTheory.CompanionTheory.LimV.indSpan_finStable (U₁ : Submodule ℂ (Sm E r)) (U₂ : Submodule ℂ (Sm E s)) :
    FinStable (indSpan U₁ U₂) := by sorry
