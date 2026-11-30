-- Prove2me | Theorems.hex_c6.hex_b2.Thm_ThreeSum_LightTernaryWantedCanonical_leaf_meets
-- name    : ThreeSum.LightTernaryWantedCanonical.leaf_meets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T10:05:21.600082+00:00
-- url     : https://prove2.me/theorems/c6b219e0-1bbd-4657-88d0-3bf535ee79e0
-- title:
--   Light Ternary Wanted Canonical: leaf meets
-- statement:
--   The leaf emits original position, canonical word address, and map-vector code.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightTernaryWantedCanonical.lean#L76-L94
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightTernaryWantedCanonical.lean#L76-L94

import Definitions.hex_12.hex_2a.Def_Submission_ThreeSum_TernaryWantedLittleEndian
import Definitions.hex_8d.hex_5a.Def_Submission_ThreeSum_LightSignedFiniteTable
import Definitions.hex_91.hex_ef.Def_Submission_ThreeSum_LightTernaryDivide
import Definitions.hex_69.hex_a7.Def_Submission_ThreeSum_LightResidues
import Definitions.hex_37.hex_9d.Def_Submission_ThreeSum_WantedPairs
import Definitions.hex_82.hex_d3.Def_Submission_ThreeSum_LightTernaryWantedCanonical
import Theorems.hex_33.hex_5b.Thm_ThreeSum_TernaryWantedCanonicalPairs_wantedCodes_length
import Theorems.hex_b1.hex_ec.Thm_ThreeSum_TernaryWantedCanonicalPairs_wantedCodes_succ
import Theorems.hex_41.hex_1c.Thm_ThreeSum_TernaryWantedCanonical_codeLimit_base
import Theorems.hex_df.hex_74.Thm_ThreeSum_TernaryWantedCanonical_codeLimit_child
import Theorems.hex_13.hex_01.Thm_ThreeSum_TernaryWantedCanonical_wantedCodes_length
import Theorems.hex_ae.hex_f8.Thm_ThreeSum_TernaryWantedCanonical_wantedCodes_succ
import Theorems.hex_1b.hex_ee.Thm_ThreeSum_TernaryWantedLittleEndian_wantedCodes_length
import Theorems.hex_fa.hex_cc.Thm_ThreeSum_TernaryWantedLittleEndian_wantedCodes_succ
import Theorems.hex_02.hex_eb.Thm_ThreeSum_TernaryWantedRadix_child_target_bound
import Theorems.hex_20.hex_34.Thm_ThreeSum_TernaryWantedRadix_codeLimit_base
import Theorems.hex_fd.hex_d3.Thm_ThreeSum_TernaryWantedRadix_codeLimit_child
import Theorems.hex_76.hex_69.Thm_ThreeSum_TernaryWantedRadix_localBucket_eq_of_emod
import Theorems.hex_d7.hex_36.Thm_ThreeSum_TernaryWantedRadix_mem_localBucket
import Theorems.hex_01.hex_4f.Thm_ThreeSum_TernaryWantedRadix_wantedCodes_length
import Theorems.hex_6e.hex_d7.Thm_ThreeSum_TernaryWantedRadix_wantedCodes_succ
import Theorems.hex_de.hex_be.Thm_ThreeSum_TernaryWantedRadix_wantedOutputs_length_le
attribute [local simp] ThreeSum.TernaryWantedCanonical.wantedCodes_length
attribute [local simp] ThreeSum.TernaryWantedCanonicalPairs.wantedCodes_length
attribute [local simp] ThreeSum.TernaryWantedLittleEndian.wantedCodes_length
attribute [local simp] ThreeSum.TernaryWantedRadix.mem_localBucket


set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryWantedCanonical
open Light
open TernaryWantedRadix (localBucket mem_localBucket localBucket_eq_of_emod wantedOutputs wantedOutputs_length_le child_target_bound codeLimit codeLimit_base codeLimit_child)
open TernaryWantedLittleEndian (wantedCodes wantedCodes_length wantedCodes_succ encode)
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
variable {lim : Limits} {Prog : Program} {d : ℕ}

theorem ThreeSum.LightTernaryWantedCanonical.leaf_meets {pMain pDivide pEmod P R S : ℕ} {raws : List ℤ} {words maps : List ℕ}
    (hmain : Prog[pMain]? = some (body pMain pDivide pEmod P R S raws words maps))
    (x : ℤ) (code scale mapCode mapScale original dst work : ℕ) (μ : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hs : dst+3 ≤ lim.space)
    (hc : (code : ℤ) ≤ lim.word) (hm : (mapCode : ℤ) ≤ lim.word) (ho : (original : ℤ) ≤ lim.word) :
    Meets lim Prog pMain d [0,x,code,scale,mapCode,mapScale,original,dst,work] μ 40
      (fun r ν => r=((dst+3 : ℕ) : ℤ) ∧
        Seg ν dst [(original : ℤ),(code : ℤ),(mapCode : ℤ)] ∧ Kept μ ν dst) := by sorry
