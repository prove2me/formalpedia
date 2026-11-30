-- Prove2me | Theorems.hex_6a.hex_5d.Thm_GlobalTheory_K5_small_traces_subgroup
-- name    : GlobalTheory.K5.small_traces_subgroup
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T17:57:04.397129+00:00
-- url     : https://prove2.me/theorems/6a5dd9d0-24b1-5ea8-8a3d-1ce202b84327
-- title:
--   K5: small traces subgroup
-- statement:
--   The K5 construction uses the small traces subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmallTracesSubgroupGaloisTowerTop.lean#L14-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmallTracesSubgroupGaloisTowerTop.lean#L14-L65

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_5d.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationTowerZetaSubOneStatement
import Definitions.hex_08.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfCosetRepresentativeTraceStatement
import Definitions.hex_16.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationAlmostEtaleTowerFixerStatement
import Definitions.hex_2b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedFieldAlmostEtaleSubgroupOfStatement
import Definitions.hex_2b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerCosetRepresentativeTraceEqOfLtOneStatement
import Definitions.hex_07.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmallTracesSubgroupGaloisTowerTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
open GlobalTheory GlobalTheory.K5

theorem GlobalTheory.K5.small_traces_subgroup : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω],
    p ≠ 2 → IsClo p Ω → ∀ (T : Tower p Ω) (H : Subgroup (Gal p Ω)), H ≤ ⨅ n, Gn T n →
    ∀ (S : Finset Ω) (j : ℕ), 1 ≤ j → ∃ (y : Ω) (E : Finset (Gal p Ω)), IsInt p y ∧
      (∀ g ∈ E, g ∈ H) ∧ (∀ h ∈ H, ∃! g, g ∈ E ∧ h y = g y ∧ ∀ s ∈ S, h s = g s) ∧
      ∑ g ∈ E, g y = T.ζ j - 1 := by sorry
