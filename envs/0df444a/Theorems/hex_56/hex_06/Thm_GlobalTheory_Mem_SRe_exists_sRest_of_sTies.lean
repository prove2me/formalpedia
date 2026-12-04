-- Prove2me | Theorems.hex_56.hex_06.Thm_GlobalTheory_Mem_SRe_exists_sRest_of_sTies
-- name    : GlobalTheory.Mem.SRe.exists_sRest_of_sTies
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:06:31.068357+00:00
-- url     : https://prove2.me/theorems/5606e7b8-09bb-53ec-a68f-57533cbae101
-- title:
--   SRe: exists s Rest of s Ties
-- statement:
--   The SRe construction uses the exists s Rest of s Ties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SameDegreeZeroFormsSelf.lean#L123-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SameDegreeZeroFormsSelf.lean#L123-L142

import Mathlib
import Definitions.hex_1d.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_SpectralTiesReal
import Definitions.hex_dc.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InstExists
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_a1.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RefilledStagesRecord
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_e6.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameDegreeZeroFormsSelf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_fc.hex_a0.Thm_PI_WeylForKWork_DimensionInduction_into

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

theorem GlobalTheory.Mem.SRe.exists_sRest_of_sTies {D : D7} (F : ∀ u, Forms0 D u) (T : Formalism.L2.SG.SpectralTiesReal.STies D) (hF : FinX T.Y)
    (tr : ∀ u, Transport T.X u (F u)) (into : ∀ u, ColDictInto T.X (tr u) T.Y.hK) (bij : ∀ u, ColDictBij T.X (tr u) T.Y.hK)
    (lev : ∀ u, LevelMatch T.X (tr u) T.Y.hK)
    (colPin : ∀ (u : D.what₂.Word) (x : D.s.Cu u),
      colDict T.X (tr u) T.Y.hK (into u) (bij u) ((T.hI hF).eCu u x) = D.s_Cu u x)
    (inst : T.X.B.I = Formalism.L2.SG.InstExistsPf.instOf D) (pin : ∀ x : T.X.B.I.E, HEq (T.X.ιE x) x)
    (G : GoodOp T.X) (rowTie : RowDictTie T.X G (T.hI hF).eHH)
    (locTied : Formalism.L2.SG.Pf.LocCP.LocTied D) : ∃ (P : SPack D F) (S : SRest P), S.toSTies = T := by sorry
