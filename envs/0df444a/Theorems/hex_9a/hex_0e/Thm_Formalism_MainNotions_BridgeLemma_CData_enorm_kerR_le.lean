-- Prove2me | Theorems.hex_9a.hex_0e.Thm_Formalism_MainNotions_BridgeLemma_CData_enorm_kerR_le
-- name    : Formalism.MainNotions.BridgeLemma.CData.enorm_kerR_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:59:14.313164+00:00
-- url     : https://prove2.me/theorems/9a0ea984-d9b1-4ec6-9bb0-afd3dcc2007f
-- title:
--   CData: enorm ker R le
-- statement:
--   The CData construction uses the enorm ker R le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L437-L442
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L437-L442

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
open Formalism.MainNotions.BridgeLemma.CData
variable (X : CData)
open Classical

theorem Formalism.MainNotions.BridgeLemma.CData.enorm_kerR_le (εN : ℝ) (x : X.I.GA) : ‖X.kerR x‖ₑ ≤ X.nearS εN x + X.farS εN x := by sorry
