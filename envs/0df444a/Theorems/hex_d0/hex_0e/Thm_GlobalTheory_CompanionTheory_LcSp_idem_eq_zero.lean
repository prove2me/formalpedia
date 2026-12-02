-- Prove2me | Theorems.hex_d0.hex_0e.Thm_GlobalTheory_CompanionTheory_LcSp_idem_eq_zero
-- name    : GlobalTheory.CompanionTheory.LcSp.idem_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:44:05.85139+00:00
-- url     : https://prove2.me/theorems/d00ee7cf-ba5b-5375-86fe-49ed3f5e745e
-- title:
--   Lc Sp: idem eq zero
-- statement:
--   The Lc Sp construction uses the idem eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoeffIterateVerschiebung.lean#L29-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoeffIterateVerschiebung.lean#L29-L50

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_32.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoeffIterateVerschiebung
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LcSp
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [CharP R p]

theorem GlobalTheory.CompanionTheory.LcSp.idem_eq_zero (u : WittVector p R) (hu : u * u = u) (h0 : u.coeff 0 = 0) : u = 0 := by sorry
