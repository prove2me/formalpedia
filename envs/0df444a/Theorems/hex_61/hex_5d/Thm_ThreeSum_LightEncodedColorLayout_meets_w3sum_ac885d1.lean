-- Prove2me | Theorems.hex_61.hex_5d.Thm_ThreeSum_LightEncodedColorLayout_meets_w3sum_ac885d1
-- name    : ThreeSum.LightEncodedColorLayout.meets_w3sum_ac885d1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T13:01:29.11224+00:00
-- url     : https://prove2.me/theorems/615d01ef-0934-4fa7-9eb1-fd74199a1882
-- title:
--   Light Encoded Color Layout: meets
-- statement:
--   The Light Encoded Color Layout construction uses the meets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightEncodedColorLayout.lean#L62-L137
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightEncodedColorLayout.lean#L62-L137

import Definitions.hex_79.hex_b6.Def_Submission_ThreeSum_EncodedColorLayout
import Definitions.hex_46.hex_04.Def_Submission_ThreeSum_LightEncodedColorLayout
import Theorems.hex_83.hex_2c.Thm_Light_SolvesN_meets
import Theorems.hex_50.hex_fb.Thm_Light_Solves_meets
import Definitions.hex_4c.hex_b6.Def_WeightedCache3SUM_Alias_be05f096c8d0157a
import Definitions.hex_da.hex_65.Def_WeightedCache3SUM_Alias_887023f6a62327ec
import Definitions.hex_64.hex_60.Def_WeightedCache3SUM_Alias_66a9a0be433f5f2b
import Definitions.hex_5c.hex_49.Def_WeightedCache3SUM_Alias_f945b0797ad8c830
import Definitions.hex_f8.hex_33.Def_WeightedCache3SUM_Alias_4c62aff33317338c
import Definitions.hex_1a.hex_d1.Def_WeightedCache3SUM_Alias_d9563e39a04084e5
import Definitions.hex_4a.hex_dd.Def_WeightedCache3SUM_Alias_fecb00c51dea7534
import Definitions.hex_ea.hex_56.Def_WeightedCache3SUM_Alias_ee0aafec5c99c3fa
import Definitions.hex_0d.hex_93.Def_WeightedCache3SUM_Alias_984b86210e82afdf
import Definitions.hex_99.hex_09.Def_WeightedCache3SUM_Alias_1109447aa6c56181
import Definitions.hex_84.hex_0f.Def_WeightedCache3SUM_Alias_4321abdf54a97fe0
import Definitions.hex_63.hex_81.Def_WeightedCache3SUM_Alias_3284ee33b9feff11
import Definitions.hex_a7.hex_f1.Def_WeightedCache3SUM_Alias_09621c124e09fb6e
import Definitions.hex_87.hex_c4.Def_WeightedCache3SUM_Alias_0eeb60918c21319a
import Definitions.hex_46.hex_70.Def_WeightedCache3SUM_Alias_f2e191e7f7b92ebc
import Definitions.hex_00.hex_4d.Def_WeightedCache3SUM_Alias_9ba359ecf22e73cc
import Definitions.hex_e1.hex_47.Def_WeightedCache3SUM_Alias_0f0d845b38fcc358
import Definitions.hex_f4.hex_a7.Def_WeightedCache3SUM_Alias_9c326f345c0ba28d
import Definitions.hex_92.hex_3d.Def_WeightedCache3SUM_Alias_d7235e9f603abd3f
import Definitions.hex_d9.hex_23.Def_WeightedCache3SUM_Alias_cd0e44d57dc54f82
import Definitions.hex_0e.hex_85.Def_WeightedCache3SUM_Alias_98152438e5b788f3
import Definitions.hex_6c.hex_12.Def_WeightedCache3SUM_Alias_ec1db2019105351a
import Definitions.hex_96.hex_55.Def_WeightedCache3SUM_Alias_e24e346b903ae22f
import Definitions.hex_18.hex_ef.Def_WeightedCache3SUM_Alias_1bc522b5c56beb35
import Definitions.hex_b7.hex_82.Def_WeightedCache3SUM_Alias_5d83a00a3f301eb9
import Definitions.hex_16.hex_83.Def_WeightedCache3SUM_Alias_35c8db9f38e66e96
import Definitions.hex_70.hex_43.Def_WeightedCache3SUM_Alias_54cf43efc96d8adf
import Definitions.hex_cd.hex_d7.Def_WeightedCache3SUM_Alias_eb65baeba73fd57c
import Definitions.hex_36.hex_a6.Def_WeightedCache3SUM_Alias_3b3552e2795ab46d
import Definitions.hex_a4.hex_0e.Def_WeightedCache3SUM_Alias_3252ff1ef14149f2
import Definitions.hex_ba.hex_41.Def_WeightedCache3SUM_Alias_737c7144994f79de
import Definitions.hex_a9.hex_c5.Def_WeightedCache3SUM_Alias_de0ba8c01a8a208c
import Definitions.hex_e2.hex_26.Def_WeightedCache3SUM_Alias_d061ef657958844a
import Definitions.hex_b6.hex_b6.Def_WeightedCache3SUM_Alias_e1d95931a2ead3e4
import Theorems.hex_09.hex_58.Thm_ThreeSum_LightModuloCounts_Procs_meets
import Definitions.hex_a2.hex_95.Def_WeightedCache3SUM_Alias_03cdb09d18890d4e
import Definitions.hex_11.hex_f0.Def_WeightedCache3SUM_Alias_d98593d0ef804094
import Definitions.hex_0e.hex_d6.Def_WeightedCache3SUM_Alias_aeb4de5e6b301b55
import Theorems.hex_fa.hex_87.Thm_ThreeSum_LightPrimality_Procs_meets
import Definitions.hex_cb.hex_41.Def_WeightedCache3SUM_Alias_137b880911028d95
import Theorems.hex_b0.hex_9b.Thm_ThreeSum_LightPrimeChain_Procs_meets
import Theorems.hex_94.hex_ef.Thm_ThreeSum_LightPrimeMinimum_Procs_meets
import Definitions.hex_84.hex_f6.Def_WeightedCache3SUM_Alias_a00dee90c4e0ea45
import Definitions.hex_3f.hex_7e.Def_WeightedCache3SUM_Alias_9b3006da0fcbdf4e
import Theorems.hex_8f.hex_c2.Thm_ThreeSum_LightScaleArray_meets
import Definitions.hex_04.hex_19.Def_WeightedCache3SUM_Alias_73246870e6a638ab
import Definitions.hex_63.hex_7b.Def_WeightedCache3SUM_Alias_f253b70ba796e513
import Definitions.hex_70.hex_77.Def_WeightedCache3SUM_Alias_280261ae8ac7fab5
import Theorems.hex_64.hex_79.Thm_ThreeSum_ReportingHostRelocation_meets

set_option autoImplicit false
open ThreeSum ThreeSum.LightEncodedColorLayout
open Light BandPartition EncodedColorLayout
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000
variable {lim : Limits} {P : Program} {d : ℕ}

theorem ThreeSum.LightEncodedColorLayout.meets_w3sum_ac885d1 {pMain pDivide n g free : ℕ} {μ : ℕ → ℤ}
    (hmain : P[pMain]?=some (body pDivide)) (hdiv : P[pDivide]?=some LightSmallDivide.body)
    (hw : (lim.space : ℤ) ≤ lim.word) (hn : 0 < n) (hg : 0 < g)
    (hspace : normalizedEnd free n g+1 ≤ lim.space)
    (hword : (word n g : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Meets lim P pMain d [n,g,free] μ (time n g)
      (fun r ν => r=(normalizedEnd free n g : ℤ) ∧ Seg ν free (normalizedHeads free n g) ∧ Kept μ ν free) := by sorry
