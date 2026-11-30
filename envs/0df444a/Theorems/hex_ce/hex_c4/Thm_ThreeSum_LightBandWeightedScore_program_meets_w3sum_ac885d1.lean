-- Prove2me | Theorems.hex_ce.hex_c4.Thm_ThreeSum_LightBandWeightedScore_program_meets_w3sum_ac885d1
-- name    : ThreeSum.LightBandWeightedScore.program_meets_w3sum_ac885d1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T12:41:46.931592+00:00
-- url     : https://prove2.me/theorems/cec47d90-09b6-4b86-bf37-106a56f8eae3
-- title:
--   Light Band Weighted Score: program meets
-- statement:
--   The Light Band Weighted Score construction uses the program meets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightBandWeightedScore.lean#L42-L151
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightBandWeightedScore.lean#L42-L151

import Definitions.hex_bd.hex_d4.Def_Submission_ThreeSum_LightBandWeightedScoreCell
import Definitions.hex_1b.hex_c9.Def_Submission_ThreeSum_LightBandWeightedScore
import Theorems.hex_f4.hex_62.Thm_ThreeSum_LightBandEnumeration_program_meets
import Theorems.hex_e2.hex_ad.Thm_ThreeSum_LightBandLookup_program_meets
import Theorems.hex_e9.hex_66.Thm_ThreeSum_LightBandWeightedScoreSlice_program_meets
import Theorems.hex_0c.hex_34.Thm_ThreeSum_LightBlockCoefficients_program_meets
import Theorems.hex_4c.hex_1a.Thm_ThreeSum_LightBooleanDot_program_meets
import Theorems.hex_a3.hex_0c.Thm_ThreeSum_LightCapacity_program_meets
import Theorems.hex_a3.hex_ec.Thm_ThreeSum_LightCyclic_program_meets
import Theorems.hex_a2.hex_25.Thm_ThreeSum_LightKaratsuba_program_meets
import Theorems.hex_1b.hex_b8.Thm_ThreeSum_LightLookupSum_program_meets
import Theorems.hex_71.hex_2d.Thm_ThreeSum_LightMaskBits_program_meets
import Theorems.hex_8c.hex_ca.Thm_ThreeSum_LightMaskErase_program_meets
import Theorems.hex_25.hex_f6.Thm_ThreeSum_LightMaskHashes_program_meets
import Theorems.hex_1a.hex_45.Thm_ThreeSum_LightModuloCounts_program_meets
import Theorems.hex_11.hex_fd.Thm_ThreeSum_LightOneHot_program_meets
import Theorems.hex_aa.hex_aa.Thm_ThreeSum_LightPrimeChain_program_meets
import Theorems.hex_62.hex_fa.Thm_ThreeSum_LightPrimeMinimum_program_meets
import Theorems.hex_0e.hex_35.Thm_ThreeSum_LightResidueHistogram_program_meets
import Theorems.hex_fa.hex_7e.Thm_ThreeSum_LightScaleArray_program_meets
import Theorems.hex_33.hex_3b.Thm_ThreeSum_LightWeightedScore_program_meets
set_option autoImplicit false
open ThreeSum ThreeSum.LightBandWeightedScore
open Light BandCandidateRows BandWeightedScore
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {lim : Limits} {d : ℕ} {μ : ℕ → ℤ} {a b c nA nB nC g recs q aux s free maxMod U : ℕ}

theorem ThreeSum.LightBandWeightedScore.program_meets_w3sum_ac885d1 (primes : ℕ → ℕ) (rs : List Record)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d + Nat.clog 2 maxMod + 6 ≤ lim.depth) (hg : 0 < g) (hq : 0 < q)
    (hqmax : q ≤ maxMod) (ha : a + nA ≤ free) (hb : b + nB ≤ free) (hc : c + nC ≤ free)
    (hrecs : recs + 4 * rs.length ≤ free) (haux : aux + s ≤ free)
    (hspace : LightWeightedScore.space free maxMod g U ≤ lim.space)
    (hword : (word maxMod nA nB nC g rs.length s U : ℤ) ≤ lim.word) (hrecords : Seg μ recs (cells rs))
    (hflag : ∀ r ∈ rs, r.flag = 0 ∨ r.flag = 1)
    (hvalid : ∀ r ∈ rs, r.flag = 1 → r.a * g ≤ nA ∧ r.b * g ≤ nB ∧ r.c * g ≤ nC) (hA : ∀ i < nA, |μ (a + i)| ≤ (U : ℤ))
    (hB : ∀ i < nB, |μ (b + i)| ≤ (U : ℤ)) (hC : ∀ i < nC, |μ (c + i)| ≤ (U : ℤ))
    (hread : ∀ i < s, μ (aux + i) = (primes i : ℤ)) (hprime : ∀ i < s, Nat.Prime (primes i))
    (hinj : ∀ i < s, ∀ j < s, primes i = primes j → i = j) (hproduct : ∀ i < s, q * primes i ≤ maxMod) :
    Meets lim program 16 d [a, b, c, nA, nB, nC, g, recs, rs.length, q, aux, s, free] μ (time maxMod g rs.length s U)
      (fun result ν =>
        result = (score primes s q nA nB nC g (fun i => μ (a + i)) (fun i => μ (b + i)) (fun i => μ (c + i)) rs : ℤ) ∧
          Kept μ ν free) := by sorry
