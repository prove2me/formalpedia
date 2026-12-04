-- Prove2me | Theorems.hex_c6.hex_d5.Thm_GlobalTheory_CompanionTheory_TowerNI_eig_prod
-- name    : GlobalTheory.CompanionTheory.TowerNI.eig_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:42:40.997232+00:00
-- url     : https://prove2.me/theorems/c6d59ef0-fafd-5554-8074-7dac99443e7a
-- title:
--   Tower NI: eig prod
-- statement:
--   The Tower NI construction uses the eig prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemMapBasis.lean#L198-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemMapBasis.lean#L198-L209

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_90.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordMem
import Definitions.hex_5a.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemSpanOfEtale
import Definitions.hex_33.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubSubSmulEqZeroOfSmulEqZero
import Definitions.hex_5d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtendedDividedPowers
import Definitions.hex_d2.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UZeroApplySelf
import Definitions.hex_0c.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatCastIsUnit
import Definitions.hex_55.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLiftToThickening
import Definitions.hex_7f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversalStatement
import Definitions.hex_35.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementPropertiesStatement
import Definitions.hex_57.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExtensionLiftStatement
import Definitions.hex_bd.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemMapBasis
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerNI
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.TowerNI.eig_prod (A : PAlg l) (ε : Eps l) (n : ℕ) (f : A ⟶ A) {d : ℕ} (c : Fin d → ℕ → A.A)
    (hc : ∀ k m, c k (m + 1) ^ l = c k m) (g : Fin d → ℕ)
    (h0 : ∀ j, PAlg.Hom.f f (c j 0) = A.s (ε.e 0) ^ (g j) * c j 0) (m : ℕ) (cc : Fin d → ℕ) :
    mapAcr f n (∏ k, A.toAcr n (WittVector.teichmuller l (c k m)) ^ cc k) =
      A.cris n (∏ k, ε.qk m ^ (g k * cc k)) * ∏ k, A.toAcr n (WittVector.teichmuller l (c k m)) ^ cc k := by sorry
