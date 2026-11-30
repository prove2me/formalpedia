-- Prove2me | Theorems.hex_c5.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_mul_entry_mem
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.mul_entry_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:10:48.509718+00:00
-- url     : https://prove2.me/theorems/c5e6f4af-b499-441c-86c1-b12056c624c2
-- title:
--   Frame At: mul entry mem
-- statement:
--   The Frame At construction uses the mul entry mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameMinorValuation.lean#L111-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameMinorValuation.lean#L111-L115

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_95.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChangeByUnitMatrix
import Definitions.hex_0a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameMinorValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
open AlgebraicGeometry CategoryTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.mul_entry_mem {Ω : Type} [Field Ω] (R : Subring Ω) {a b c : ℕ} {Y : Matrix (Fin a) (Fin b) Ω}
    {Z : Matrix (Fin b) (Fin c) Ω} (hY : ∀ i j, Y i j ∈ R) (hZ : ∀ i j, Z i j ∈ R) (i : Fin a) (j : Fin c) :
    (Y * Z) i j ∈ R := by sorry
