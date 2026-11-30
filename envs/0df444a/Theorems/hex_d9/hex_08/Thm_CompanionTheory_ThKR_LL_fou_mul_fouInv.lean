-- Prove2me | Theorems.hex_d9.hex_08.Thm_CompanionTheory_ThKR_LL_fou_mul_fouInv
-- name    : CompanionTheory.ThKR.LL.fou_mul_fouInv
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T16:27:42.132277+00:00
-- url     : https://prove2.me/theorems/d90844cb-29eb-44a4-9411-ad91b8edf42e
-- title:
--   LL: fou mul fou Inv
-- statement:
--   The LL construction uses the fou mul fou Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/ThickeningEstimates/LieGroupReduction/IsoOfIntegral.lean#L137-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/ThickeningEstimates/LieGroupReduction/IsoOfIntegral.lean#L137-L140

import Definitions.hex_5f.hex_d7.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_HasDerivAtSchwartzToL2
import Definitions.hex_64.hex_d7.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_IsoOfIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex SchwartzMap Matrix GlobalTheory.RealWeil CompanionTheory.ThKF.E Filter Topology
open scoped Real RealInnerProductSpace FourierTransform
open CompanionTheory CompanionTheory.ThKR CompanionTheory.ThKR.LL
variable {l : Type} [Fintype l]

theorem CompanionTheory.ThKR.LL.fou_mul_fouInv : fou l * fouInv l = 1 := by sorry
