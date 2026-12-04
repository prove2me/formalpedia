-- Prove2me | Theorems.hex_52.hex_24.Thm_Formalism_L2_SG_Pf_IdMeet_coe_conj_level_subgroup
-- name    : Formalism.L2.SG.Pf.IdMeet.coe_conj_level_subgroup
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T14:36:44.487685+00:00
-- url     : https://prove2.me/theorems/522420fd-a88e-5562-a7b8-731b55c58042
-- title:
--   Id Meet: coe conj level subgroup
-- statement:
--   The Id Meet construction uses the coe conj level subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdMeetVolIndexPf.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdMeetVolIndexPf.lean#L45-L49

import Definitions.hex_f0.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetVolSteps
import Definitions.hex_f3.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCoverPf
import Definitions.hex_9e.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDensePf
import Definitions.hex_95.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_NatSmulMulEq
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_79.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetVolIndexPf
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdMeet
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical ENNReal
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.IdBlocks Formalism.L2.SG.Full
  Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem Formalism.L2.SG.Pf.IdMeet.coe_conj_level_subgroup (hK : X.LevelSubgroupCharacter) (c : X.B.I.Gf) :
    (((concreteLevelAdelicSubset X hK).map (MulAut.conj c).toMonoidHom : Subgroup X.B.I.Gf) : Set X.B.I.Gf) =
      (fun y => c⁻¹ * y * c) ⁻¹' X.K2 := by sorry
