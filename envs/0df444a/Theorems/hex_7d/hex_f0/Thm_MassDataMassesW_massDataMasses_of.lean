-- Prove2me | Theorems.hex_7d.hex_f0.Thm_MassDataMassesW_massDataMasses_of
-- name    : MassDataMassesW.massDataMasses_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:54:49.202353+00:00
-- url     : https://prove2.me/theorems/7df03369-8ecb-5b3f-9ce0-0e17d4fea764
-- title:
--   Mass Data Masses W: mass Data Masses of
-- statement:
--   The Mass Data Masses W construction uses the mass Data Masses of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/MassDataMassesOf.lean#L7-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/MassDataMassesOf.lean#L7-L14

import Definitions.hex_8b.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StrongApproxN
import Definitions.hex_e5.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MassDataMassesOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.SG.TypedSets
open MassDataMassesW

theorem MassDataMassesW.massDataMasses_of (hM : MassAll) (hN : NVolAll) :
    ∀ {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I)
      (hK : X.LevelSubgroupCharacter) (FdN FdN' : Set X.B.I.Ginf) (u u' : D.what₂.Word)
      (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E) (L : Formalism.L2.SG.TypedSets.LocIn (Formalism.L2.SG.TypedSets.TypX X))
      (A : Formalism.L2.SG.TypedSets.AnIn), Formalism.L2.SG.TypedSets.InMassesAt X hb hK FdN FdN' u u' X0 L A := by sorry
