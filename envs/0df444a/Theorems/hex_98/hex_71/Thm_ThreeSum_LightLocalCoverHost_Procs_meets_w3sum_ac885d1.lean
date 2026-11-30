-- Prove2me | Theorems.hex_98.hex_71.Thm_ThreeSum_LightLocalCoverHost_Procs_meets_w3sum_ac885d1
-- name    : ThreeSum.LightLocalCoverHost.Procs.meets_w3sum_ac885d1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T12:22:32.038806+00:00
-- url     : https://prove2.me/theorems/9871041e-30ee-477b-b42e-3d6b771442c4
-- title:
--   Procs: meets
-- statement:
--   The Procs construction uses the meets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightLocalCoverHost.lean#L49-L169
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightLocalCoverHost.lean#L49-L169

import Definitions.hex_89.hex_ac.Def_Submission_ThreeSum_LightLocalCoverTables
import Definitions.hex_91.hex_47.Def_Submission_ThreeSum_LightWeightGather
import Definitions.hex_1c.hex_5e.Def_Submission_ThreeSum_LightLocalCoverHost
import Definitions.hex_f4.hex_a7.Def_WeightedCache3SUM_Alias_9c326f345c0ba28d
import Definitions.hex_92.hex_3d.Def_WeightedCache3SUM_Alias_d7235e9f603abd3f
import Definitions.hex_6e.hex_dc.Def_WeightedCache3SUM_Alias_f318d8b49c9fc733
import Definitions.hex_1c.hex_42.Def_WeightedCache3SUM_Alias_2b9c97c844160a97
import Theorems.hex_55.hex_aa.Thm_ThreeSum_LightCoverSelect_Procs_meets
import Theorems.hex_d4.hex_70.Thm_ThreeSum_LightCoverSelect_meets
import Definitions.hex_db.hex_3a.Def_WeightedCache3SUM_Alias_7c6295bca57f98dc
import Theorems.hex_2b.hex_67.Thm_ThreeSum_LightHashHistogram_Procs_meets
import Definitions.hex_dd.hex_db.Def_WeightedCache3SUM_Alias_d5eaa25d4585cc6b
import Definitions.hex_6a.hex_e1.Def_WeightedCache3SUM_Alias_da105011ac4dcdd4
import Definitions.hex_6e.hex_84.Def_WeightedCache3SUM_Alias_04fc0611b78e7896
import Definitions.hex_ba.hex_6c.Def_WeightedCache3SUM_Alias_a64b3be7ea8b7b19
import Definitions.hex_ba.hex_41.Def_WeightedCache3SUM_Alias_737c7144994f79de
import Definitions.hex_a9.hex_c5.Def_WeightedCache3SUM_Alias_de0ba8c01a8a208c
import Definitions.hex_e2.hex_26.Def_WeightedCache3SUM_Alias_d061ef657958844a
import Definitions.hex_b6.hex_b6.Def_WeightedCache3SUM_Alias_e1d95931a2ead3e4
import Definitions.hex_0e.hex_d6.Def_WeightedCache3SUM_Alias_aeb4de5e6b301b55
import Definitions.hex_6b.hex_e5.Def_WeightedCache3SUM_Alias_9176929b72776235
import Definitions.hex_fc.hex_ce.Def_WeightedCache3SUM_Alias_e6a24ed55341e959
import Definitions.hex_3f.hex_7e.Def_WeightedCache3SUM_Alias_9b3006da0fcbdf4e
import Theorems.hex_8f.hex_c2.Thm_ThreeSum_LightScaleArray_meets
import Definitions.hex_04.hex_19.Def_WeightedCache3SUM_Alias_73246870e6a638ab
import Definitions.hex_7d.hex_22.Def_WeightedCache3SUM_Alias_66dd70707634c020
import Definitions.hex_fc.hex_48.Def_WeightedCache3SUM_Alias_cdc5e7727f35fd80
import Definitions.hex_37.hex_2b.Def_WeightedCache3SUM_Alias_de9d37b5900d1a92
import Definitions.hex_e5.hex_7f.Def_WeightedCache3SUM_Alias_a495b72bdff1a7b5
import Definitions.hex_14.hex_0c.Def_WeightedCache3SUM_Alias_b5410f4bcc10d599

set_option autoImplicit false
open ThreeSum ThreeSum.LightLocalCoverHost
open Light LocalCoverBounds GlobalEncoding LightLocalCoverSchedule LightLocalCoverTables
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {lim : Limits} {P : Program} {d : ℕ}

theorem ThreeSum.LightLocalCoverHost.Procs.meets_w3sum_ac885d1 {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {h masks bitPtr maps raw0 raw1 hist0 hist1 matrixPtr work scheduleMaps : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+512*h+6 ≤ lim.depth)
    (hspace : LightLocalCoverCandidate.space work (512*h)
      (LocalMaskGraph.vertexCount (512*h) h) (localPrime h) ≤ lim.space)
    (hmasks : masks+LocalMaskGraph.vertexCount (512*h) h ≤ maps)
    (hbits : bitPtr+LocalMaskGraph.vertexCount (512*h) h*(512*h) ≤ maps)
    (hmaps : maps+rows h*(2*(512*h)) ≤ raw0)
    (hraw0 : raw0+2*LocalMaskGraph.vertexCount (512*h) h ≤ raw1)
    (hraw1 : raw1+2*LocalMaskGraph.vertexCount (512*h) h ≤ hist0)
    (hhist0 : hist0+rows h*localPrime h ≤ hist1)
    (hhist1 : hist1+rows h*localPrime h ≤ matrixPtr)
    (hmatrix : matrixPtr+rows h*cols h ≤ work)
    (hschedule : work+LightCoverGreedy.total (rows h) (cols h) (scheduleSize h) ≤ scheduleMaps)
    (houtSpace : scheduleMaps+scheduleSize h*(2*(512*h)) ≤ lim.space)
    (hword : (word h : ℤ) ≤ lim.word)
    (hmaskRead : ∀ i < LocalMaskGraph.vertexCount (512*h) h,
      μ (masks+i) = (LocalMaskGraph.maskAt (512*h) h i : ℤ))
    (hbitsRead : ∀ i < LocalMaskGraph.vertexCount (512*h) h, ∀ j < 512*h,
      μ (bitPtr+i*(512*h)+j) = (LocalCoverMatrix.bits (512*h) h i j : ℤ)) :
    Meets lim P pMain d
      [512*h,localPrime h,rows h,LocalMaskGraph.vertexCount (512*h) h,localBucketCap h,
        masks,bitPtr,maps,raw0,raw1,hist0,hist1,matrixPtr,work,scheduleSize h,scheduleMaps]
      μ (time h)
      (fun r ν => r = (scheduleMaps : ℤ) ∧
        Data ν h maps hist0 hist1 matrixPtr ∧ ScheduleRows ν h scheduleMaps ∧
        (∀ s : Occurrence h,
          ν (LightCoverGreedy.out work (rows h) (cols h)+s.val) = (candidateAt h s : ℤ)) ∧
        Kept μ ν maps) := by sorry
