-- Prove2me | Theorems.hex_61.hex_92.Thm_Formalism_L2_Th1_A_Fgl2_inv_map
-- name    : Formalism.L2.Th1.A.Fgl2.inv_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T01:43:25.33269+00:00
-- url     : https://prove2.me/theorems/6192791d-8631-4d27-9c7b-496e17ceb532
-- title:
--   Fgl2: inv map
-- statement:
--   The Fgl2 construction uses the inv map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/WeierstrassTwoTorsion/WeierstrassSubstitution/FormalLogarithmBaseChange.lean#L472-L483
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/WeierstrassTwoTorsion/WeierstrassSubstitution/FormalLogarithmBaseChange.lean#L472-L483

import Definitions.hex_31.hex_7c.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementG
import Definitions.hex_e6.hex_90.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FlowBasic
import Definitions.hex_73.hex_95.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FlowThird
import Definitions.hex_08.hex_fb.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_CompInv
import Definitions.hex_5f.hex_72.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_CurveSer
import Definitions.hex_ec.hex_9e.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_EqWSerSubst
import Definitions.hex_6c.hex_11.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_LogExp
import Definitions.hex_f4.hex_2f.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FormalGroupEqWSeries
import Definitions.hex_93.hex_71.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FormalLogarithmBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u v
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
open Formalism.L2.Th1.A.Fgl2
local notation "L" i => MvPowerSeries.coeff (Finsupp.single i 1)
local notation "cc" => MvPowerSeries.constantCoeff

theorem Formalism.L2.Th1.A.Fgl2.inv_map {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : R →+* S)
    (W : WeierstrassCurve R) :
    PowerSeries.map φ (MvPowerSeries.subst (![X, iSer W] : Fin 2 → R⟦X⟧) (fgl W))
      = MvPowerSeries.subst (![X, iSer (W.map φ)] : Fin 2 → S⟦X⟧) (fgl (W.map φ)) := by sorry
