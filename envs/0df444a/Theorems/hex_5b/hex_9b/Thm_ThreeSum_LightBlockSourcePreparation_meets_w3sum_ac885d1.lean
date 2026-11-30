-- Prove2me | Theorems.hex_5b.hex_9b.Thm_ThreeSum_LightBlockSourcePreparation_meets_w3sum_ac885d1
-- name    : ThreeSum.LightBlockSourcePreparation.meets_w3sum_ac885d1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T12:30:45.236215+00:00
-- url     : https://prove2.me/theorems/5b9b2041-54e2-48bc-9262-d397ffbcfaf5
-- title:
--   Light Block Source Preparation: meets
-- statement:
--   The Light Block Source Preparation construction uses the meets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightBlockSourcePreparation.lean#L20-L89
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightBlockSourcePreparation.lean#L20-L89

import Definitions.hex_44.hex_2e.Def_Submission_ThreeSum_LightSourcePreparation
import Definitions.hex_22.hex_e0.Def_Submission_ThreeSum_BlockSourceFlags
import Definitions.hex_d5.hex_10.Def_Submission_ThreeSum_LightBlockSourcePreparation
import Definitions.hex_f4.hex_a7.Def_WeightedCache3SUM_Alias_9c326f345c0ba28d
import Definitions.hex_f4.hex_d3.Def_WeightedCache3SUM_Alias_244efc85702348f3
import Definitions.hex_92.hex_3d.Def_WeightedCache3SUM_Alias_d7235e9f603abd3f
import Definitions.hex_6e.hex_dc.Def_WeightedCache3SUM_Alias_f318d8b49c9fc733
import Definitions.hex_1c.hex_42.Def_WeightedCache3SUM_Alias_2b9c97c844160a97
import Theorems.hex_55.hex_aa.Thm_ThreeSum_LightCoverSelect_Procs_meets
import Theorems.hex_d4.hex_70.Thm_ThreeSum_LightCoverSelect_meets
import Definitions.hex_db.hex_3a.Def_WeightedCache3SUM_Alias_7c6295bca57f98dc
import Theorems.hex_2b.hex_67.Thm_ThreeSum_LightHashHistogram_Procs_meets
import Definitions.hex_ba.hex_41.Def_WeightedCache3SUM_Alias_737c7144994f79de
import Definitions.hex_a9.hex_c5.Def_WeightedCache3SUM_Alias_de0ba8c01a8a208c
import Definitions.hex_e2.hex_26.Def_WeightedCache3SUM_Alias_d061ef657958844a
import Definitions.hex_b6.hex_b6.Def_WeightedCache3SUM_Alias_e1d95931a2ead3e4
import Definitions.hex_0e.hex_d6.Def_WeightedCache3SUM_Alias_aeb4de5e6b301b55
import Definitions.hex_6b.hex_e5.Def_WeightedCache3SUM_Alias_9176929b72776235
import Definitions.hex_3f.hex_7e.Def_WeightedCache3SUM_Alias_9b3006da0fcbdf4e
import Theorems.hex_8f.hex_c2.Thm_ThreeSum_LightScaleArray_meets
import Definitions.hex_04.hex_19.Def_WeightedCache3SUM_Alias_73246870e6a638ab
import Definitions.hex_96.hex_aa.Def_WeightedCache3SUM_Alias_bff01fd4b2900a53
import Definitions.hex_18.hex_03.Def_WeightedCache3SUM_Alias_8f9b8fc511f535d5
import Definitions.hex_46.hex_fa.Def_WeightedCache3SUM_Alias_4bb45babfe810a30
import Definitions.hex_f5.hex_22.Def_WeightedCache3SUM_Alias_a076d5b93ecac4d9
import Definitions.hex_bf.hex_ec.Def_WeightedCache3SUM_Alias_e80b8f80e26e0eba
import Definitions.hex_45.hex_90.Def_WeightedCache3SUM_Alias_d4ec36c7dcd9fa6e
import Definitions.hex_c3.hex_65.Def_WeightedCache3SUM_Alias_b9dca0c4b48e489f
import Definitions.hex_7d.hex_22.Def_WeightedCache3SUM_Alias_66dd70707634c020
import Definitions.hex_fc.hex_48.Def_WeightedCache3SUM_Alias_cdc5e7727f35fd80

set_option autoImplicit false
open ThreeSum ThreeSum.LightBlockSourcePreparation
open Light BlockRows BlockIndex BlockEncoding BlockCoefficientRows BlockSourceFlags
open LocalCoverBounds GlobalEncoding
set_option maxHeartbeats 1700000
variable {lim : Limits} {P : Program} {d : ℕ}

theorem ThreeSum.LightBlockSourcePreparation.meets_w3sum_ac885d1 {pMain : ℕ} (C : LightSourcePreparation.Procs P pMain)
    {μ : ℕ → ℤ} {h J occ maps candidates histL histR masks n coeff0 coeff1 rawLeft rawRight flags
      bitBase rowOut work : ℕ}
    (o : Occurrences h J) (sets : ℕ → Finset (Coord J (512*h)))
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*(512*h)+5 ≤ lim.depth)
    (hocc : occ+J ≤ coeff0) (hmaps : maps+2*(512*h)*scheduleSize h ≤ coeff0)
    (hcandidates : candidates+scheduleSize h ≤ coeff0)
    (hleft : histL+LightLocalCoverSchedule.rows h*localPrime h ≤ coeff0)
    (hright : histR+LightLocalCoverSchedule.rows h*localPrime h ≤ coeff0)
    (hmasks : masks+n ≤ coeff0) (hc0 : coeff0+J*(512*h) ≤ coeff1)
    (hc1 : coeff1+J*(512*h) ≤ rawLeft) (hrawLeft : rawLeft+n ≤ rawRight)
    (hrawRight : rawRight+n ≤ flags) (hflags : flags+2*n+2 ≤ bitBase)
    (hbits : bitBase+J*(512*h) ≤ rowOut) (hrowOut : rowOut+2 ≤ work)
    (hspace : LightSourcePreparation.space work J (512*h) (localPrime h) ≤ lim.space)
    (hword : (LightSourcePreparation.word J (512*h) (localPrime h) (localPrime h)
      ((512*h).choose h) (localBucketCap h) : ℤ) ≤ lim.word)
    (hoccRead : ∀ j < J, μ (occ+j) = (occurrenceIndices o j : ℤ))
    (hcandidateRead : ∀ s : Occurrence h,
      μ (candidates+s.val) = (LightLocalCoverSchedule.candidateAt h s : ℤ))
    (hread0 : ∀ s < scheduleSize h, ∀ a < 512*h,
      μ (maps+2*(512*h)*s+a) = (mapRow h false s a : ℤ))
    (hread1 : ∀ s < scheduleSize h, ∀ a < 512*h,
      μ (maps+2*(512*h)*s+512*h+a) = (mapRow h true s a : ℤ))
    (hcountL : ∀ k < LightLocalCoverSchedule.rows h, ∀ r < localPrime h,
      μ (histL+k*localPrime h+r) = (leftCount h k r : ℤ))
    (hcountR : ∀ k < LightLocalCoverSchedule.rows h, ∀ r < localPrime h,
      μ (histR+k*localPrime h+r) = (rightCount h k r : ℤ))
    (hmaskRead : ∀ i < n,
      μ (masks+i) = (SubsetAddress.subsetMask (indexSet (sets i)) : ℤ)) :
    Meets lim P pMain d
      [J,512*h,h,localPrime h,localBucketCap h,occ,maps,candidates,histL,histR,masks,n,
        coeff0,coeff1,rawLeft,rawRight,flags,bitBase,rowOut,work]
      μ (LightSourcePreparation.time n J (512*h) (localPrime h)) (fun _ ν =>
        (∀ i < n, ν (rawLeft+i) = endpointLeft o (sets i)) ∧
        (∀ i < n, ν (rawRight+i) = endpointRight o (sets i)) ∧
        (∀ i < n, ν (flags+i) = (if LeftAllowed o (sets i) then 1 else 0 : ℕ)) ∧
        (∀ i < n, ν (flags+n+i) = (if RightAllowed o (sets i) then 1 else 0 : ℕ)) ∧
        Kept μ ν coeff0) := by sorry
