-- Prove2me | Theorems.hex_d1.hex_3e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FinAll_mem_or_inv_mem
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.FinAll.mem_or_inv_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T17:48:41.767631+00:00
-- url     : https://prove2.me/theorems/d13e2a1f-4409-5549-8d66-8c1956dcd76f
-- title:
--   Fin All: mem or inv mem
-- statement:
--   The Fin All construction uses the mem or inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteConstantAllHolds.lean#L72-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteConstantAllHolds.lean#L72-L80

import Mathlib
import Definitions.hex_c1.hex_77.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FinConstFor
import Definitions.hex_17.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperNormalCompactificationStatement
import Definitions.hex_ff.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HermitianSignatureBasisStatement
import Definitions.hex_f6.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLinePAdicBoundStatement
import Definitions.hex_13.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeValuationAgreeStatement
import Definitions.hex_b1.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLinePAdicFrameStatement
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteConstantAllHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FinAll
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.FinAll.mem_or_inv_mem {F : Type} [Field F] {O : Type} [CommRing O] (β : O →+* F) {p : Nat.Primes}
    (κ : F →+* ℂ_[p]) (h : ∀ x, ‖κ x‖ ≤ 1 ↔ x ∈ β.range) (x : F) : x ∈ β.range ∨ x⁻¹ ∈ β.range := by sorry
