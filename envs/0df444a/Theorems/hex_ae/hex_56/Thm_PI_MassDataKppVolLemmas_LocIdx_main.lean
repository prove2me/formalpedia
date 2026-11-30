-- Prove2me | Theorems.hex_ae.hex_56.Thm_PI_MassDataKppVolLemmas_LocIdx_main
-- name    : PI.MassDataKppVolLemmas.LocIdx_main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:46:06.309771+00:00
-- url     : https://prove2.me/theorems/ae5601b0-0ce5-5256-b288-13e56ad8807b
-- title:
--   Mass Data Kpp Vol Lemmas: Loc Idx main
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Loc Idx main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/LocIdx.lean#L57-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/LocIdx.lean#L57-L93

import Mathlib
import Definitions.hex_9b.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_MassDataKppVolOf
import Definitions.hex_ca.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdxLift
import Definitions.hex_9d.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StKHolds
import Definitions.hex_09.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_HaarIdx
import Definitions.hex_04.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Topology
open scoped ENNReal TensorProduct
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)

theorem PI.MassDataKppVolLemmas.LocIdx_main (hK : X.LevelSubgroupCharacter) (hL : X.LevelSubgroupNormalized) (p : TypX X) :
    ∃ K : Subgroup (HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J),
      (K : Set (HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J)) = Kv X.B.I.cm.sig X.B.I.J (lamS X) p.1 ∧
      IsCompact (K : Set (HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J)) ∧ LocIdx_Asub X hb hK p ≤ K ∧
      IsOpen (LocIdx_Asub X hb hK p : Set (HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J)) ∧
      (LocIdx_Asub X hb hK p).relIndex K ≠ 0 := by sorry
