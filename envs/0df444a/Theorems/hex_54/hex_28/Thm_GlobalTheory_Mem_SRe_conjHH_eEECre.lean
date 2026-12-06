-- Prove2me | Theorems.hex_54.hex_28.Thm_GlobalTheory_Mem_SRe_conjHH_eEECre
-- name    : GlobalTheory.Mem.SRe.conjHH_eEECre
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:47:33.531778+00:00
-- url     : https://prove2.me/theorems/5428491f-6d57-5aa0-ad34-5a2bab29cdcf
-- title:
--   SRe: conj HH e EECre
-- statement:
--   The SRe construction uses the conj HH e EECre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsSameFOfDiv.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsSameFOfDiv.lean#L50-L51

import Mathlib
import Definitions.hex_e6.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameDegreeZeroFormsSelf
import Definitions.hex_14.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ECure
import Definitions.hex_09.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ColDictIsomReTr
import Definitions.hex_7b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinXSpectralRedivisionFullChoices
import Definitions.hex_ee.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSameFOfDiv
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
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict Formalism.L2.SG.RowDict Formalism.L2.Forms Formalism.L2.SG.TermOp Formalism.L2.SG.Full
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (Z : New D)
set_option maxHeartbeats 4000000

theorem GlobalTheory.Mem.SRe.conjHH_eEECre {X : HidaSetting D} (G : GoodOp X) (x : EEC X G) :
    conjHH (reX Z X) (reG Z G) (eEECre Z G x) = eHHre Z X (conjHH X G x) := by sorry
