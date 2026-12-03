-- Prove2me | Theorems.hex_89.hex_50.Thm_P2M_massDataMasses_of__3fc10c54eef1
-- name    : P2M_massDataMasses_of__3fc10c54eef1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:29:07.575204+00:00
-- url     : https://prove2.me/theorems/895044d3-2fd6-5947-b0b1-1ed3e5f10c90
-- title:
--   P2 M mass Data Masses of  3fc10c54eef1: P2 M mass Data Masses of  3fc10c54eef1
-- statement:
--   The P2 M mass Data Masses of  3fc10c54eef1 construction uses the P2 M mass Data Masses of  3fc10c54eef1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/MassDataMasses.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/MassDataMasses.lean#L8-L14

import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_3d.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_Assembly
import Definitions.hex_e9.hex_d4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_FundamentalDomainOfCompactOpen
import Definitions.hex_f7.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ContinuousCrdAllSymm
import Definitions.hex_b8.hex_f6.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MassDataMasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.SG.TypedSets

theorem P2M_massDataMasses_of__3fc10c54eef1 (hH : MassDataMassesW.HinfCompact) (hK : MassDataMassesW.KCompactOpen)
    (hC : MassDataMassesW.ClassFinite) (hSA : MassDataMassesW.StrongApproxN) :
    ∀ {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I)
      (hK : X.LevelSubgroupCharacter) (FdN FdN' : Set X.B.I.Ginf) (u u' : D.what₂.Word)
      (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E) (L : Formalism.L2.SG.TypedSets.LocIn (Formalism.L2.SG.TypedSets.TypX X))
      (A : Formalism.L2.SG.TypedSets.AnIn), Formalism.L2.SG.TypedSets.InMassesAt X hb hK FdN FdN' u u' X0 L A := by sorry

alias «massDataMasses_of'» := P2M_massDataMasses_of__3fc10c54eef1
