-- Prove2me | Theorems.hex_a6.hex_7b.Thm_ThreeSum_LightSourceStages_ZetaProcs_meets
-- name    : ThreeSum.LightSourceStages.ZetaProcs.meets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T12:07:28.73658+00:00
-- url     : https://prove2.me/theorems/a67be8c4-a224-4fc3-a4d4-c29033f4b79d
-- title:
--   Zeta Procs: meets
-- statement:
--   The Zeta Procs construction uses the meets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightSourceStages.lean#L52-L66
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightSourceStages.lean#L52-L66

import Definitions.hex_9d.hex_a1.Def_Submission_ThreeSum_LightSourceBuild
import Definitions.hex_7b.hex_37.Def_Submission_ThreeSum_SourceTableLayout
import Definitions.hex_fa.hex_65.Def_Submission_ThreeSum_LightZetaStages
import Definitions.hex_ec.hex_be.Def_Submission_ThreeSum_LightSourceStages
import Definitions.hex_2f.hex_7a.Def_WeightedCache3SUM_Alias_31257a44f822c74e
import Definitions.hex_a9.hex_c5.Def_WeightedCache3SUM_Alias_de0ba8c01a8a208c
import Theorems.hex_bf.hex_b1.Thm_ThreeSum_LightSourceBuild_Procs_meets
import Definitions.hex_f5.hex_b5.Def_WeightedCache3SUM_Alias_27f79aa230fbddf9
import Definitions.hex_37.hex_03.Def_WeightedCache3SUM_Alias_5b14bc7229a63f1e
import Theorems.hex_04.hex_5c.Thm_ThreeSum_LightSourceResidues_meets
import Definitions.hex_77.hex_af.Def_WeightedCache3SUM_Alias_f29d07b5f5ce2e2c
import Definitions.hex_9f.hex_e6.Def_WeightedCache3SUM_Alias_098d503c7eb426c7
import Definitions.hex_30.hex_5c.Def_WeightedCache3SUM_Alias_037fdff845f4735d
import Definitions.hex_ed.hex_55.Def_WeightedCache3SUM_Alias_8a94481881de516b
import Definitions.hex_bb.hex_02.Def_WeightedCache3SUM_Alias_c0e528b1e0cee255
import Definitions.hex_78.hex_e7.Def_WeightedCache3SUM_Alias_44f02ed11cdb23f7
import Definitions.hex_0e.hex_34.Def_WeightedCache3SUM_Alias_d110f06b53aa1a96
import Definitions.hex_68.hex_69.Def_WeightedCache3SUM_Alias_197272b1cee37ac5

set_option autoImplicit false
open ThreeSum ThreeSum.LightSourceStages
open Light SubsetAddress LightSubsetAddress LightPascal LightZetaCell
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
variable {lim : Limits} {P : Program} {d : ℕ}

theorem ThreeSum.LightSourceStages.ZetaProcs.meets {pMain : ℕ} (C : ZetaProcs P pMain)
    {μ : ℕ → ℤ} {L cut base maskBase work U : ℕ} (f : Finset (Fin L) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ L)
    (hdata : base+(L+1)*downsetCap L cut ≤ maskBase)
    (hmasks : maskBase+downsetCap L cut ≤ work)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : ((2^L*U : ℕ) : ℤ) ≤ lim.word)
    (hread : TableAt μ base cut f) (hvalues : ∀ T, T.card ≤ cut → |f T| ≤ U)
    (hd : d+L+7 ≤ lim.depth) :
    Meets lim P pMain d [L,cut,base,maskBase,work] μ (LightZetaStages.time L cut)
      (fun _ ν => LightZetaStages.StoredThrough ν base cut f L ∧
        KeptBut μ ν maskBase base ((L+1)*downsetCap L cut)) := by sorry
