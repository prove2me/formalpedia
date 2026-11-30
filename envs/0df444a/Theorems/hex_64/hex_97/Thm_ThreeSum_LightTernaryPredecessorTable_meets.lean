-- Prove2me | Theorems.hex_64.hex_97.Thm_ThreeSum_LightTernaryPredecessorTable_meets
-- name    : ThreeSum.LightTernaryPredecessorTable.meets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T10:09:16.161219+00:00
-- url     : https://prove2.me/theorems/649745b8-82c7-4340-86e4-fd8cbb1b1682
-- title:
--   Light Ternary Predecessor Table: meets
-- statement:
--   The Light Ternary Predecessor Table construction uses the meets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightTernaryPredecessorTable.lean#L86-L215
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightTernaryPredecessorTable.lean#L86-L215

import Definitions.hex_05.hex_cb.Def_Submission_ThreeSum_LightTernaryPredecessor
import Definitions.hex_19.hex_82.Def_Submission_ThreeSum_LightTernaryPredecessorTable
import Definitions.hex_1a.hex_d1.Def_WeightedCache3SUM_Alias_d9563e39a04084e5
import Definitions.hex_ba.hex_41.Def_WeightedCache3SUM_Alias_737c7144994f79de
import Definitions.hex_a9.hex_c5.Def_WeightedCache3SUM_Alias_de0ba8c01a8a208c
import Theorems.hex_42.hex_50.Thm_ThreeSum_LightTernaryPass_meets
import Theorems.hex_75.hex_1f.Thm_ThreeSum_LightTernaryPredecessor_meets
import Theorems.hex_4d.hex_ff.Thm_ThreeSum_LightTernaryRankTable_meets
import Theorems.hex_bb.hex_4c.Thm_ThreeSum_LightTernaryRank_meets
import Theorems.hex_ed.hex_5e.Thm_ThreeSum_SubsetAddress_IsMask_high
import Theorems.hex_ec.hex_ec.Thm_ThreeSum_SubsetAddress_IsMask_low

set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryPredecessorTable
open Light ThreeSum.LightSubsetAddress ThreeSum.LightTernaryPredecessor
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {lim : Limits} {P : Program}

theorem ThreeSum.LightTernaryPredecessorTable.meets {pMain pCell pDigit pZero pErase pRank pSearch N low high a n powers
    bank nb bv near nn nv L T active dst stride d : ℕ}
    (hmain : P[pMain]?=some (body pCell pDigit))
    (hcell : P[pCell]?=some (LightTernaryPredecessor.body pDigit pZero pErase pRank pSearch))
    (hdigit : P[pDigit]?=some (LightTernaryCodes.digitBody pErase))
    (hzero : P[pZero]?=some (LightTernaryCodes.zeroBody pErase))
    (herase : P[pErase]?=some (LightMaskErase.body pErase))
    (hrank : P[pRank]?=some (LightTernaryRank.body pDigit))
    (hsearch : P[pSearch]?=some (LightBandLookup.searchBody pSearch))
    (μ : ℕ → ℤ) (codes bankCodes nearCodes bi ni : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (ha : a+n≤dst) (hbankSpace : bank+nb≤dst) (hnearSpace : near+nn≤dst)
    (hspace : powers+(2*N+1)≤dst) (hdst : dst+2*stride*n≤lim.space)
    (hbankVals : bv+nb≤lim.space) (hnearVals : nv+nn≤lim.space)
    (hword : ((nb+nn+2^(2*N+1)+2*N+32 : ℕ) : ℤ)≤lim.word)
    (hcontrols : ((T+active+stride+16 : ℕ) : ℤ)≤lim.word)
    (hread : ∀ j<n, μ (a+j)=(codes j : ℤ))
    (hbankRead : ∀ j<nb, μ (bank+j)=(bankCodes j : ℤ))
    (hnearRead : ∀ j<nn, μ (near+j)=(nearCodes j : ℤ))
    (hbankSorted : ∀ j k, j<k → k<nb → bankCodes j<bankCodes k)
    (hnearSorted : ∀ j k, j<k → k<nn → nearCodes j<nearCodes k)
    (hpowers : Powers μ powers (2*N)) (hcodes : ∀ j<n, codes j<2^(2*N))
    (hlow : low≤2*N) (hhigh : high≤2*N) (hL : L≤2*N)
    (hnb : nb<2^L) (hnn : nn<2^L) (hnbpos : 0<nb)
    (hactive : active≤1) (hstride : 0<stride)
    (hbi : ∀ j<n, active≠0 → digit N low high (codes j)≠0 →
      predRank N low high (codes j)≤T → bi j<nb ∧ bankCodes (bi j)=code N low high (codes j))
    (hni : ∀ j<n, active≠0 → digit N low high (codes j)≠0 →
      T<predRank N low high (codes j) → ni j<nn ∧ nearCodes (ni j)=code N low high (codes j))
    (hd : d+2*N+4≤lim.depth) :
    Meets lim P pMain d [N,low,high,a,n,powers,bank,nb,bv,near,nn,nv,L,T,active,dst,stride]
      μ (time N L n)
      (fun _ ν => (∀ j<n, RecordAt ν dst stride n j N low high (codes j) T active bv nv (bi j) (ni j)) ∧
        KeptApart μ ν dst stride n ∧ SameOutside μ ν dst (2*stride*n)) := by sorry
