-- Prove2me | Theorems.hex_d6.hex_be.Thm_P2M_massDataColumns_of__cbff14890d89
-- name    : P2M_massDataColumns_of__cbff14890d89
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T17:50:01.665993+00:00
-- url     : https://prove2.me/theorems/d6beca32-d90e-5363-830a-99072b8b890a
-- title:
--   P2 M mass Data Columns of  cbff14890d89: P2 M mass Data Columns of  cbff14890d89
-- statement:
--   The P2 M mass Data Columns of  cbff14890d89 construction uses the P2 M mass Data Columns of  cbff14890d89 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/MassDataColumns.lean#L76-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/MassDataColumns.lean#L76-L96

import Definitions.hex_0c.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_ColsDimStepOf
import Definitions.hex_4c.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_UnitaryLevelClosureSubgroup
import Definitions.hex_e8.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxGroup
import Definitions.hex_c1.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxTop
import Definitions.hex_2f.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_OpenCompact
import Mathlib
import Definitions.hex_7d.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_ClassCount
import Definitions.hex_f4.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_Transfer
import Definitions.hex_4e.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_Unfold
import Definitions.hex_a6.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HinfCpt
import Definitions.hex_24.hex_71.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxAsm
import Definitions.hex_4b.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HModelAllOf
import Definitions.hex_82.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_LevelClauseAdaptedBasis
import Definitions.hex_b6.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HAdaptRed
import Definitions.hex_de.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_AdaptedBasisEveryPlace
import Definitions.hex_be.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MassUnfoldGenHolds
import Definitions.hex_68.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_IsHermNDOfSetting
import Definitions.hex_68.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ContinuousSplitA
import Definitions.hex_64.hex_b2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MassDataColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW.MassDataColumns

theorem P2M_massDataColumns_of__cbff14890d89 (hAI : ∀ I : Formalism.MainNotions.S.AutInst, Formalism.L2.SG.AdBridge.AdBridgeIso I)
    (hGF : ∀ I : Formalism.MainNotions.S.AutInst, Formalism.L2.SG.AdBridge.AdBridgeGF I)
    (hAK : ∀ I : Formalism.MainNotions.S.AutInst, Formalism.L2.SG.AdBridge.AdBridgeK I) (hN : NeatKuStep) (hF : ClassFinStep)
    (hE : FinHAHomeo) (hK2 : LevelOpenCompact) (hKc : KsetCompactAll) (hInf : InfHAHomeo) (hHS : HStepInf)
    (hHC : HinfCompactBundle) :
    ∀ {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I)
      (hK : X.LevelSubgroupCharacter) (FdN FdN' : Set X.B.I.Ginf) (u u' : D.what₂.Word)
      (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E)
      (L : Formalism.L2.SG.TypedSets.LocIn (Formalism.L2.SG.TypedSets.TypX X)) (A : Formalism.L2.SG.TypedSets.AnIn),
      Formalism.L2.SG.TypedSets.InColumnsAt X hb hK FdN FdN' u u' X0 L A := by sorry

alias «massDataColumns_of'» := P2M_massDataColumns_of__cbff14890d89
