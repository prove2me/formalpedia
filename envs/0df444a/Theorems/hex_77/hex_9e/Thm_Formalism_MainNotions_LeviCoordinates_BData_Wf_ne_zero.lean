-- Prove2me | Theorems.hex_77.hex_9e.Thm_Formalism_MainNotions_LeviCoordinates_BData_Wf_ne_zero
-- name    : Formalism.MainNotions.LeviCoordinates.BData.Wf_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:18:35.442143+00:00
-- url     : https://prove2.me/theorems/779e2423-2e31-5a5f-8f07-412e7c746de0
-- title:
--   BData: Wf ne zero
-- statement:
--   The BData construction uses the Wf ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/BesselExistenceUniformOfFacts.lean#L223-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/BesselExistenceUniformOfFacts.lean#L223-L233

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
attribute [instance] BData.hN BData.hI BData.hC BData.vN BData.vI BData.vF
open Formalism.MainNotions.LeviCoordinates.BData
variable (X : BData)
variable {X}

theorem Formalism.MainNotions.LeviCoordinates.BData.Wf_ne_zero {B : X.H → X.Vp} {χ : Mat X.k X.r → ℝ} (hχ : X.IsCut B χ)
    (hm : AEStronglyMeasurable (fun x => X.Wf B χ (Matrix.of x)) X.ν) (hp : X.Pairing B) : l2SG X.ν (X.Wf B χ) ≠ 0 := by sorry
