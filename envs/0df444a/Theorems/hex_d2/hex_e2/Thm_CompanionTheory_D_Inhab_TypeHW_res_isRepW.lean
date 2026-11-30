-- Prove2me | Theorems.hex_d2.hex_e2.Thm_CompanionTheory_D_Inhab_TypeHW_res_isRepW
-- name    : CompanionTheory.D.Inhab.TypeHW.res_isRepW
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:30:47.165204+00:00
-- url     : https://prove2.me/theorems/d2e2502d-4d57-5db4-b125-832aa52e2dc3
-- title:
--   Type HW: res is Rep W
-- statement:
--   The Type HW construction uses the res is Rep W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/TypeHW.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/TypeHW.lean#L22-L31

import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_85.hex_35.Def_CompanionTheory_HarishChandraModules_NonemptyRepresentations_TypeHW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Inhab CompanionTheory.D.Inhab.TypeHW
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P
variable {k r : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

theorem CompanionTheory.D.Inhab.TypeHW.res_isRepW {z : Fin (2 * r + k + 1) → ℂ} {S : Submodule ℂ W} {π : Mx k r → (W →L[ℂ] W)}
    (hπ : IsRepW k r z π) (hS : ∀ h ∈ UWset k r z, ∀ v ∈ S, π h v ∈ S) : IsRepW k r z (res S π) := by sorry
