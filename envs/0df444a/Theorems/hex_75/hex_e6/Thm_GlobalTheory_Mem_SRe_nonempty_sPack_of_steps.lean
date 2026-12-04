-- Prove2me | Theorems.hex_75.hex_e6.Thm_GlobalTheory_Mem_SRe_nonempty_sPack_of_steps
-- name    : GlobalTheory.Mem.SRe.nonempty_sPack_of_steps
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:06:31.92671+00:00
-- url     : https://prove2.me/theorems/75e65a92-5019-5719-821e-ce07a53f4c7d
-- title:
--   SRe: nonempty s Pack of steps
-- statement:
--   The SRe construction uses the nonempty s Pack of steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SameDegreeZeroFormsSelf.lean#L146-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SameDegreeZeroFormsSelf.lean#L146-L183

import Mathlib
import Definitions.hex_1d.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_SpectralTiesReal
import Definitions.hex_dc.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InstExists
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_a1.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RefilledStagesRecord
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_e6.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameDegreeZeroFormsSelf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict Formalism.L2.SG.RowDict Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.Mem.SRe.nonempty_sPack_of_steps {D : D7} (F : ∀ u, Forms0 D u) (hG : Formalism.L2.SG.ConcreteSettingExists.GapHyp D)
    (hC : Formalism.L2.SG.SplitPrimeNormLemmas.CoefWeightedLoc) (s1 : Formalism.L2.SG.SplitPrimeNormLemmas.LatExists D) (s2 : Formalism.L2.SG.SplitPrimeNormLemmas.PsiExists D)
    (s3 : Formalism.L2.SG.SplitPrimeNormLemmas.RefExists D) (s4 : Formalism.L2.SG.SplitPrimeNormLemmas.XuExists D) (s5 : Formalism.L2.SG.SplitPrimeNormLemmas.BunExists D)
    (s6 : Formalism.L2.SG.SplitPrimeNormLemmas.PiExists D) (s7 : Formalism.L2.SG.SplitPrimeNormLemmas.MuExists D) (s8 : GlobalTheory.St.WBlkExists D)
    (s9 : Formalism.L2.SG.SplitPrimeNormLemmas.MExists D) (s10 : GlobalTheory.St.RescaleStep3 D) (tw : GlobalTheory.St.WittExists D) (t0 : GlobalTheory.St.GenusMatch D F)
    (t3 : GlobalTheory.St.LevelConj D F) (t4 : GlobalTheory.St.HcExists D F) (t5 : GlobalTheory.St.JExists D F)
    (hY : ∀ X : HidaSetting D, Nonempty (Formalism.L2.SG.Full.Full X))
    (hF : ∀ (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X), FinX Y) (hD : GlobalTheory.St.ColDictCore D)
    (hN : ∀ (X : HidaSetting D) (hK : X.LevelSubgroupCharacter) (u : D.what₂.Word), Formalism.L2.SG.ColsDim.StabTriv (iotaF X u) (Ku X u hK))
    (hg : ∀ X : HidaSetting D, Nonempty (GoodOp X)) : Nonempty (SPack D F) := by sorry
