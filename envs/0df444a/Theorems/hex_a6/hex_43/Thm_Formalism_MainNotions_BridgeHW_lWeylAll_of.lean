-- Prove2me | Theorems.hex_a6.hex_43.Thm_Formalism_MainNotions_BridgeHW_lWeylAll_of
-- name    : Formalism.MainNotions.BridgeHW.lWeylAll_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:48:50.501798+00:00
-- url     : https://prove2.me/theorems/a6435f8a-a680-5eb7-a7fe-aa76ef11f846
-- title:
--   Bridge HW: l Weyl All of
-- statement:
--   The Bridge HW construction uses the l Weyl All of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeHW.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeHW.lean#L15-L16

import Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension
import Definitions.hex_64.hex_2f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeHW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeHW
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
variable {eps : ℝ} (Fm : FamP eps)
variable [Fact Formalism.MainNotions.DiscreteSeriesWeylDimension.HighestWeightExists]

theorem Formalism.MainNotions.BridgeHW.lWeylAll_of (weylLawBound : LocalBesselAndTopKernel.FirstSizeStatement) (gc : AdmissibleBoundsFromSource.GivC) : AdmissibleBoundsFromSource.FamilyWeylDimension Fm gc := by sorry
