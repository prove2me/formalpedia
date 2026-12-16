-- Prove2me | Theorems.hex_a3.hex_07.Thm_GlobalTheory_PolFan_StrictData_evalZ_zero
-- name    : GlobalTheory.PolFan.StrictData.evalZ_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:32:31.976292+00:00
-- url     : https://prove2.me/theorems/a307f884-e959-5200-9a6b-f59560a505cc
-- title:
--   Strict Data: eval Z zero
-- statement:
--   The Strict Data construction uses the eval Z zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUniformStrictnessAndFaceCutBounds.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUniformStrictnessAndFaceCutBounds.lean#L44-L46

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllEqOfInRCone
import Definitions.hex_ce.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonDenominatorStrictnessSmoothFan
import Definitions.hex_e7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMultCellsAmongOfIsPolyFan
import Definitions.hex_3d.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyFanFaceCutByIntLinearFormIsCell
import Definitions.hex_22.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormFromFinsupp
import Definitions.hex_be.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniformStrictnessAndFaceCutBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.StrictData
variable {O : Type} [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] {bar : O → O} {φ : InvFun O}
  {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]

theorem GlobalTheory.PolFan.StrictData.evalZ_zero (hP : IsPolyFanOn bar φ X) : φ.evalZ (0 : LinearMap.BilinForm ℤ X) = 0 := by sorry
