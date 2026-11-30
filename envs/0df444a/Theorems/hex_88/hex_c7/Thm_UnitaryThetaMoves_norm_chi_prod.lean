-- Prove2me | Theorems.hex_88.hex_c7.Thm_UnitaryThetaMoves_norm_chi_prod
-- name    : UnitaryThetaMoves.norm_chi_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:10:23.230597+00:00
-- url     : https://prove2.me/theorems/88c7bde6-00fc-5505-beb1-8d2d2623bb35
-- title:
--   Unitary Theta Moves: norm chi prod
-- statement:
--   The Unitary Theta Moves construction uses the norm chi prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/CokernelIndexFactors/ThirdMomentLaw.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/CokernelIndexFactors/ThirdMomentLaw.lean#L24-L31

import Mathlib
import Definitions.hex_61.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_IdxSmith
import Definitions.hex_40.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_ThirdMomentLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UnitaryThetaMoves
variable {C : Type*} [NormedField C] {Γ : Type*} [CommGroup Γ]
variable {V : Type*} [Fintype V]

theorem UnitaryThetaMoves.norm_chi_prod (χ : Γ →* Cˣ) (t : V → Γ) (Q : V → ℕ) (a : V → ℤ)
    (ht : ∀ v, ‖((χ (t v) : Cˣ) : C)‖ = ‖(Q v : C)‖) :
    ‖((χ (∏ v, t v ^ a v) : Cˣ) : C)‖ = ∏ v, ‖(Q v : C)‖ ^ a v := by sorry
