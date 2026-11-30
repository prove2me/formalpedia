-- Prove2me | Theorems.hex_d0.hex_96.Thm_GlobalTheory_CompanionTheory_GrpOnto_val_sub_one
-- name    : GlobalTheory.CompanionTheory.GrpOnto.val_sub_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:36:00.564026+00:00
-- url     : https://prove2.me/theorems/d0967b87-ccea-5a97-9951-0d6ff024ee8c
-- title:
--   Grp Onto: val sub one
-- statement:
--   The Grp Onto construction uses the val sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCochainCoordinateExtension.lean#L24-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCochainCoordinateExtension.lean#L24-L38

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

theorem GlobalTheory.CompanionTheory.GrpOnto.val_sub_one {P : ℕ} [NeZero P] (z : ZMod P) :
    (z.val ≠ 0 → (z - 1).val = z.val - 1) ∧ (z.val = 0 → (z - 1).val = P - 1) := by sorry
