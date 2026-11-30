-- Prove2me | Theorems.hex_bc.hex_4b.Thm_Formalism_L2_Th1_A_CubeR_iSer_subst_cc
-- name    : Formalism.L2.Th1.A.CubeR.iSer_subst_cc
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T19:17:46.898282+00:00
-- url     : https://prove2.me/theorems/bc4bd213-2515-4db0-ae16-e49bd05f1de3
-- title:
--   Cube R: i Ser subst cc
-- statement:
--   The Cube R construction uses the i Ser subst cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/WeierstrassTwoTorsion/WeierstrassSubstitution/FormalGroupConstCoeffZero.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/WeierstrassTwoTorsion/WeierstrassSubstitution/FormalGroupConstCoeffZero.lean#L48-L50

import Definitions.hex_f7.hex_45.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementI
import Definitions.hex_b1.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowTwoTorsionWp
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_9e.hex_52.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FormalGroupConstCoeffZero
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
open Formalism.L2.Th1.A.CubeR
open Univ CurveSer
local notation "cc" => MvPowerSeries.constantCoeff
variable {σ : Type*} {A : Type u} {B : Type v} [CommRing A] [CommRing B]

theorem Formalism.L2.Th1.A.CubeR.iSer_subst_cc (W : WeierstrassCurve A) {a : MvPowerSeries σ A} (ha : cc a = 0) :
    cc ((iSer W).subst a) = 0 := by sorry
