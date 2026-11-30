-- Prove2me | Theorems.hex_c9.hex_a1.Thm_UnitaryThetaMoves_hn_of_idx
-- name    : UnitaryThetaMoves.hn_of_idx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:10:16.637124+00:00
-- url     : https://prove2.me/theorems/c9a162b9-b64e-51d0-9fbc-ddeed84518bb
-- title:
--   Unitary Theta Moves: hn of idx
-- statement:
--   The Unitary Theta Moves construction uses the hn of idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/CokernelIndexFactors/ThirdMomentLaw.lean#L120-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/CokernelIndexFactors/ThirdMomentLaw.lean#L120-L126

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

theorem UnitaryThetaMoves.hn_of_idx {V : Type*} [Fintype V] (M₀ M₀' : ℕ) (Q : V → ℕ) (a a' : V → ℤ) (nv : V → ℕ)
    (hpos : ∀ v, 0 ≤ idxExp M₀ M₀' (a v) (a' v))
    (hnv : ∀ v, nv v = Q v ^ (idxExp M₀ M₀' (a v) (a' v)).toNat) :
    (((∏ v, nv v : ℕ)) : C) = ∏ v, (Q v : C) ^ idxExp M₀ M₀' (a v) (a' v) := by sorry
