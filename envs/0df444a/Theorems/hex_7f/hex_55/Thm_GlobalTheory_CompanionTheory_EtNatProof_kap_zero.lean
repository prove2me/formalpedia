-- Prove2me | Theorems.hex_7f.hex_55.Thm_GlobalTheory_CompanionTheory_EtNatProof_kap_zero
-- name    : GlobalTheory.CompanionTheory.EtNatProof.kap_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:27:19.882644+00:00
-- url     : https://prove2.me/theorems/7f5595c6-f58d-54a9-8612-db364003bce3
-- title:
--   Et Nat Proof: kap zero
-- statement:
--   The Et Nat Proof construction uses the kap zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KapZero.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KapZero.lean#L22-L26

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_f9.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KapZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EtNatProof

theorem GlobalTheory.CompanionTheory.EtNatProof.kap_zero (hKap : KapSpec) (hTw : TwZero) (hGen : InGen) (q : ℕ) [NeZero q] {U : Scheme.{0}}
    (ζ ξ : Prim q Γ(U, ⊤)) (f : LocallyConstant U (ZMod q)) : kap 0 ζ f = kap 0 ξ f := by sorry
