-- Prove2me | Theorems.hex_83.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Ht_lineHt_map_scale
-- name    : GlobalTheory.CompanionTheory.Ar.Ht.lineHt_map_scale
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:56:36.57413+00:00
-- url     : https://prove2.me/theorems/83a7e7b6-c515-4914-9429-69fc1d907075
-- title:
--   Ht: line Ht map scale
-- statement:
--   The Ht construction uses the line Ht map scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LineHeightInvariantScaling.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LineHeightInvariantScaling.lean#L9-L10

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5a.hex_43.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_LineHtInvariantBaseChangeScaling
import Definitions.hex_98.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineHeightInvariantScaling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht

theorem GlobalTheory.CompanionTheory.Ar.Ht.lineHt_map_scale : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (A : HermLine ι) (L : Type) [Field L] [NumberField L] (L' : Type) [Field L'] [NumberField L'] (e : L →+* L') (w : (Σ k, ι k) → L) (c : K → L'), (∀ k, ∃ i, w ⟨k, i⟩ ≠ 0) → (∀ k, c k ≠ 0) → lineHt A L' (fun p => c p.1 * e (w p)) = lineHt A L w := by sorry
