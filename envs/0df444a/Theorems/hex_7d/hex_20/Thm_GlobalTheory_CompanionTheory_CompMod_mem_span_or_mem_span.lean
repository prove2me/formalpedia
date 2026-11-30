-- Prove2me | Theorems.hex_7d.hex_20.Thm_GlobalTheory_CompanionTheory_CompMod_mem_span_or_mem_span
-- name    : GlobalTheory.CompanionTheory.CompMod.mem_span_or_mem_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:26:36.077619+00:00
-- url     : https://prove2.me/theorems/7d20fcd6-0041-5d8e-9f9b-9781c66161e0
-- title:
--   Comp Mod: mem span or mem span
-- statement:
--   The Comp Mod construction uses the mem span or mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ComparableModSquareLocalization.lean#L19-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ComparableModSquareLocalization.lean#L19-L60

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_ae.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftIdempotentAdicComplete
import Definitions.hex_6c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComparableModSquareLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CompMod

theorem GlobalTheory.CompanionTheory.CompMod.mem_span_or_mem_span {S : Type} [CommRing S] (ϖ : S)
    [IsAdicComplete (Ideal.span {ϖ}) S] (h0 : Val0 (S ⧸ Ideal.span {ϖ ^ 2}))
    (P : Ideal S) (hP : P.IsPrime) (f g : S ⧸ compI P) :
    f ∈ Ideal.span {g, Ideal.Quotient.mk (compI P) ϖ ^ 2} ∨
      g ∈ Ideal.span {f, Ideal.Quotient.mk (compI P) ϖ ^ 2} := by sorry
