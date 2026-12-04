-- Prove2me | Theorems.hex_90.hex_0a.Thm_GlobalTheory_CompanionTheory_ContUniv_eq_sum_of_mul_sub
-- name    : GlobalTheory.CompanionTheory.ContUniv.eq_sum_of_mul_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:58:12.032198+00:00
-- url     : https://prove2.me/theorems/900a054c-7ee9-5e61-8b1d-d004ae8eee2b
-- title:
--   Cont Univ: eq sum of mul sub
-- statement:
--   The Cont Univ construction uses the eq sum of mul sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulSubEqZeroOfSum.lean#L145-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulSubEqZeroOfSum.lean#L145-L149

import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_3d.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantToZModPow
import Definitions.hex_6b.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulSubEqZeroOfSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContUniv
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.ContUniv.eq_sum_of_mul_sub {R I : Type} [CommRing R] [Fintype I] {a b : I → R}
    (h1 : ∑ i, a i = 1) {x : R} (hx : ∀ i, a i * (x - b i) = 0) : x = ∑ i, a i * b i := by sorry
