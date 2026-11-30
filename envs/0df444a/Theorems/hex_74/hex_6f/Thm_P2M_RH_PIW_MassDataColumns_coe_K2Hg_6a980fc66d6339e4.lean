-- Prove2me | Theorems.hex_74.hex_6f.Thm_P2M_RH_PIW_MassDataColumns_coe_K2Hg_6a980fc66d6339e4
-- name    : P2M_RH_PIW_MassDataColumns_coe_K2Hg_6a980fc66d6339e4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:03:50.269133+00:00
-- url     : https://prove2.me/theorems/746ff4e3-339c-5216-93f5-2bbd4129aaa4
-- title:
--   P2 M RH PIW Mass Data Columns coe K2 Hg 6a980fc66d6339e4: P2 M RH PIW Mass Data Columns coe K2 Hg 6a980fc66d6339e4
-- statement:
--   The P2 M RH PIW Mass Data Columns coe K2 Hg 6a980fc66d6339e4 construction uses the P2 M RH PIW Mass Data Columns coe K2 Hg 6a980fc66d6339e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/PrincipalCongruenceLeLevel.lean#L93-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/PrincipalCongruenceLeLevel.lean#L93-L123

import Definitions.hex_1d.hex_0c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_LevelComponentsSurjective
import Definitions.hex_c6.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_LocRed
import Definitions.hex_e8.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxGroup
import Definitions.hex_11.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocKMem
import Definitions.hex_a3.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CstNatCastApply
import Definitions.hex_1b.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_PrincipalCongruenceLeLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct Matrix
variable {D : D7}

theorem P2M_RH_PIW_MassDataColumns_coe_K2Hg_6a980fc66d6339e4 (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (u : D.what₂.Word) :
    (unitaryLevelClosureSubgroup X hb u : Set (Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u))) = Subtype.val ⁻¹' K2u X hb u := by sorry

alias «PIW».«MassDataColumns».«coe_K2Hg» := P2M_RH_PIW_MassDataColumns_coe_K2Hg_6a980fc66d6339e4
