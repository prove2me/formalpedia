-- Prove2me | Theorems.hex_69.hex_1a.Thm_masses_at_instance
-- name    : masses_at_instance
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:51:34.804812+00:00
-- url     : https://prove2.me/theorems/691a46fb-b747-436e-9870-f308fa71832d
-- title:
--   masses at instance: masses at instance
-- statement:
--   The masses at instance construction uses the masses at instance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/MassDataMasses.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/MassDataMasses.lean#L16-L23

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

theorem masses_at_instance (hH : MassDataMassesW.HinfCompact) (hC : MassDataMassesW.ClassFinite)
    (hSA : MassDataMassesW.StrongApproxN) :
    ∀ {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I)
      (hK : X.LevelSubgroupCharacter) (FdN FdN' : Set X.B.I.Ginf) (u u' : D.what₂.Word)
      (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E) (L : Formalism.L2.SG.TypedSets.LocIn (Formalism.L2.SG.TypedSets.TypX X))
      (A : Formalism.L2.SG.TypedSets.AnIn), Formalism.L2.SG.TypedSets.InMassesAt X hb hK FdN FdN' u u' X0 L A := by sorry
