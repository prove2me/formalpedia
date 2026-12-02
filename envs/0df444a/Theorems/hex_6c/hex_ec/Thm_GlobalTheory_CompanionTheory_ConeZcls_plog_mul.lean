-- Prove2me | Theorems.hex_6c.hex_ec.Thm_GlobalTheory_CompanionTheory_ConeZcls_plog_mul
-- name    : GlobalTheory.CompanionTheory.ConeZcls.plog_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:40:44.896123+00:00
-- url     : https://prove2.me/theorems/6cec7858-1f97-509b-8291-1adfbdebb15b
-- title:
--   Cone Zcls: plog mul
-- statement:
--   The Cone Zcls construction uses the plog mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeCocycleClassIndependent.lean#L145-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeCocycleClassIndependent.lean#L145-L149

import Mathlib
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_6e.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedLogMultiplicative
import Definitions.hex_b3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdeal
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeZcls
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}

theorem GlobalTheory.CompanionTheory.ConeZcls.plog_mul (T : Thick (smFun X q)) (s : ℕ) (hs : T.pdPow s = ⊥) (a b : T.Bˣ) (ha : (a : T.B) - 1 ∈ T.J)
    (hb : (b : T.B) - 1 ∈ T.J) :
    plogK T.δ s (((a * b : T.Bˣ) : T.B) - 1) = plogK T.δ s ((a : T.B) - 1) + plogK T.δ s ((b : T.B) - 1) := by sorry
