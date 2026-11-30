-- Prove2me | Theorems.hex_b0.hex_2d.Thm_CompanionTheory_D_Inhab_TypeHW_res_capRep
-- name    : CompanionTheory.D.Inhab.TypeHW.res_capRep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:22:43.340135+00:00
-- url     : https://prove2.me/theorems/b02d29a6-e881-46d7-8d18-bff7e81c2c33
-- title:
--   Type HW: res cap Rep
-- statement:
--   The Type HW construction uses the res cap Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/TypeHW.lean#L33-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/NonemptyRepresentations/TypeHW.lean#L33-L48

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

theorem CompanionTheory.D.Inhab.TypeHW.res_capRep {z : Fin (2 * r + k + 1) → ℂ} {S : Submodule ℂ W} {π : Mx k r → (W →L[ℂ] W)}
    (hπ : IsRepW k r z π) (hS : ∀ h ∈ UWset k r z, ∀ v ∈ S, π h v ∈ S) {m : ℕ}
    {Bs : Fin m → Fin (2 * r + k + 1) → ℂ} (hB : IsFrameOf k r [z] Bs) (w : ℂ) (v : S) :
    ((capRep k r (res S π) Bs w v : S) : W) = capRep k r π Bs w v := by sorry
