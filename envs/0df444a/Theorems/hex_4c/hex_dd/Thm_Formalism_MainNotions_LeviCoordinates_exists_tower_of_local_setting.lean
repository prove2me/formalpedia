-- Prove2me | Theorems.hex_4c.hex_dd.Thm_Formalism_MainNotions_LeviCoordinates_exists_tower_of_local_setting
-- name    : Formalism.MainNotions.LeviCoordinates.exists_tower_of_local_setting
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:20:13.370978+00:00
-- url     : https://prove2.me/theorems/4cdd3ca8-f3b5-5829-a51f-c67d1ddc6cea
-- title:
--   Levi Coordinates: exists tower of local setting
-- statement:
--   The Levi Coordinates construction uses the exists tower of local setting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/ExistsTowerOfLocalSetting.lean#L375-L465
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/ExistsTowerOfLocalSetting.lean#L375-L465

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
import Definitions.hex_de.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ExistsTowerOfLocalSetting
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
open scoped InnerProductSpace
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.BasicNotions Formalism.BasicNotions.TH

theorem Formalism.MainNotions.LeviCoordinates.exists_tower_of_local_setting (D : D7) (X : ThetaX D) (z : Fin (2 * D.R.rS + D.R.k + 1) → ℂ) (c : Fin D.R.rS → ℂ)
    (u : Fin D.R.k → ℝ) (v : Fin (D.R.k - 1) → ℝ) (b : Fin (2 * D.R.rS + 2) → ℝ)
    (hS : RealPlaceNumericalSetting D.R.k D.R.rS z c u v b) :
    ∃ P : TPar D, Hyp3 X P ∧ ∀ τ, towerParamU P τ = u ∧ towerParamV P τ = v ∧ towerParamB P τ = b := by sorry
