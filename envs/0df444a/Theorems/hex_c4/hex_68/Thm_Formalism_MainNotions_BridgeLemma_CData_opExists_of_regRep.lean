-- Prove2me | Theorems.hex_c4.hex_68.Thm_Formalism_MainNotions_BridgeLemma_CData_opExists_of_regRep
-- name    : Formalism.MainNotions.BridgeLemma.CData.opExists_of_regRep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:59:33.936159+00:00
-- url     : https://prove2.me/theorems/c46835d7-4cf4-4c50-9221-cca20e25d54f
-- title:
--   CData: op Exists of reg Rep
-- statement:
--   The CData construction uses the op Exists of reg Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L1010-L1042
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L1010-L1042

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

theorem Formalism.MainNotions.BridgeLemma.CData.opExists_of_regRep (hR : X.RegRep) (hφ : Integrable X.φ (X.I.muA X.μf)) : X.OpExists := by sorry
