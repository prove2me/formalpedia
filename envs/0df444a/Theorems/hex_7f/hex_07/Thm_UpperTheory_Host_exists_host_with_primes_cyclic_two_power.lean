-- Prove2me | Theorems.hex_7f.hex_07.Thm_UpperTheory_Host_exists_host_with_primes_cyclic_two_power
-- name    : UpperTheory.Host.exists_host_with_primes_cyclic_two_power
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:56:59.434375+00:00
-- url     : https://prove2.me/theorems/7f0741bc-ed87-5f4c-9997-b548a0664df5
-- title:
--   Host: exists host with primes cyclic two power
-- statement:
--   The Host construction uses the exists host with primes cyclic two power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/ExistsHostWithPrimesCyclicTwoPower.lean#L53-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/ExistsHostWithPrimesCyclicTwoPower.lean#L53-L85

import Mathlib
import Definitions.hex_25.hex_fa.Def_Development_AutomorphicArithmetic_MeanSquareBounds_pairEx
import Definitions.hex_ce.hex_51.Def_Development_AutomorphicArithmetic_CharacterBoxes_PairHyp
import Definitions.hex_ad.hex_4e.Def_Development_AutomorphicArithmetic_ShortNorms_typePrimesN
import Definitions.hex_00.hex_15.Def_Development_AutomorphicArithmetic_ShortNorms_levelPrimeN
import Definitions.hex_93.hex_02.Def_Development_AutomorphicArithmetic_ShortNorms_MulLogLeRpowEventually
import Definitions.hex_d9.hex_ad.Def_Development_AutomorphicArithmetic_CoprimeRanks_AdmChi
import Definitions.hex_00.hex_6c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHost
import Definitions.hex_e6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormPrimesImagQuadShortIntervalLowerBoundStatement
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_b4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneIffOfSqrt
import Definitions.hex_f3.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneModEqOneAndOfDvd
import Definitions.hex_de.hex_54.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHostWithPrimesCyclicTwoPower
import Theorems.hex_3b.hex_29.Thm_QH_pairEx
import Theorems.hex_44.hex_d5.Thm_UpperTheory_T3_levelPrimeN
import Theorems.hex_2d.hex_29.Thm_UpperTheory_T3_typePrimesN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Host
open Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits GlobalTheory.EX NumberField

theorem UpperTheory.Host.exists_host_with_primes_cyclic_two_power (R : Ranks) (hφ : R.toFrame = Formalism.HC.cyclicFrame R.e) (he : 2 ≤ R.e) {q d : ℕ}
    (hyp : HostHyp q d) (hbig : 4 * R.t * R.r + 1 < q ∧ 4 * R.t * R.r + 1 < d) (h3 : q ≠ 3) (B : ℕ)
    (hsp : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ B → jacobiSym (-(d : ℤ)) p = 1) (g : Fin 2 → ℕ) (hg : ∀ i, (g i).Prime)
    (hne : g 0 ≠ g 1) (h61 : ∀ i, 61 < g i) (T Lw : ℕ) (hL : 2 ≤ Lw) (hT : Odd T) :
    ∃ H : Host R, H.q = q ∧ H.d = d ∧ H.QS = 2 ^ (R.e + 2) ∧ H.splitBound = B ∧ H.g = g ∧ H.pde = 31 ∧ H.pde' = 61 ∧
      H.levelPrimes = {g 0, g 1, 31, 61, T} ∧ H.ccK = ⊤ ∧ H.TT = Finset.univ ∧ H.T2 = {0} ∧ H.Lw = Lw := by sorry
