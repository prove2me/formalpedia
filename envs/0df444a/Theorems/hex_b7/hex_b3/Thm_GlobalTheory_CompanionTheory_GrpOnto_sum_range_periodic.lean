-- Prove2me | Theorems.hex_b7.hex_b3.Thm_GlobalTheory_CompanionTheory_GrpOnto_sum_range_periodic
-- name    : GlobalTheory.CompanionTheory.GrpOnto.sum_range_periodic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:35:51.991646+00:00
-- url     : https://prove2.me/theorems/b7b35577-2514-4839-8ba3-93c11a161013
-- title:
--   Grp Onto: sum range periodic
-- statement:
--   The Grp Onto construction uses the sum range periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCochainCoordinateExtension.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCochainCoordinateExtension.lean#L9-L22

import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_a9.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothUniformExponent
import Definitions.hex_6f.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCochainCoordinateExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrpOnto

theorem GlobalTheory.CompanionTheory.GrpOnto.sum_range_periodic {A : Type*} [AddCommMonoid A] (u : ℕ → A) (p : ℕ)
    (hu : ∀ t, u (t + p) = u t) (q : ℕ) :
    ∑ t ∈ Finset.range (p * q), u t = q • ∑ t ∈ Finset.range p, u t := by sorry
