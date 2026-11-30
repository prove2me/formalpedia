-- Prove2me | Theorems.hex_98.hex_16.Thm_GlobalTheory_TensorHW_eig_shift
-- name    : GlobalTheory.TensorHW.eig_shift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T09:01:08.3158+00:00
-- url     : https://prove2.me/theorems/9816317e-4bb9-43f5-b509-af8f3aa883af
-- title:
--   Tensor HW: eig shift
-- statement:
--   The Tensor HW construction uses the eig shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightTensor.lean#L83-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HighestWeightTensor.lean#L83-L89

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory GlobalTheory.TensorHW
variable {p q : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.TensorHW.eig_shift {act : Mat p q →ₗ[ℂ] Module.End ℂ V} (hL : IsKLieAct act) (c : Ix p q → ℂ)
    {a b : Ix p q} (hab : sameBlock a b) {t : ℂ} {y : V}
    (hy : y ∈ Module.End.eigenspace (act (Matrix.diagonal c)) t) :
    act (Eab a b) y ∈ Module.End.eigenspace (act (Matrix.diagonal c)) (t + (c a - c b)) := by sorry
