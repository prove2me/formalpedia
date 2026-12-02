-- Prove2me | Theorems.hex_ba.hex_72.Thm_P2M_GlobalTheory_CompanionTheory_FKum_to__hom_89d8bc8995fb
-- name    : P2M_GlobalTheory_CompanionTheory_FKum_to__hom_89d8bc8995fb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:44:43.016813+00:00
-- url     : https://prove2.me/theorems/ba72b1c8-6b32-5cc2-be58-775678f95ee7
-- title:
--   P2 M Global Theory Companion Theory FKum to  hom 89d8bc8995fb: P2 M Global Theory Companion Theory FKum to  hom 89d8bc8995fb
-- statement:
--   The P2 M Global Theory Companion Theory FKum to  hom 89d8bc8995fb construction uses the P2 M Global Theory Companion Theory FKum to  hom 89d8bc8995fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsRoot.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsRoot.lean#L34-L36

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_01.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FKum
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_CompanionTheory_FKum_to__hom_89d8bc8995fb (B : Type) [CommRing B] (x : Γ(Spec (CommRingCat.of B), ⊤)) :
    toΓ B ((Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom x) = x := by sorry

alias «GlobalTheory».«CompanionTheory».«FKum».«toΓ_hom» := P2M_GlobalTheory_CompanionTheory_FKum_to__hom_89d8bc8995fb
