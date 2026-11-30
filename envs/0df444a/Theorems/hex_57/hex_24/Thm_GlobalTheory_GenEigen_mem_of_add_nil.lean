-- Prove2me | Theorems.hex_57.hex_24.Thm_GlobalTheory_GenEigen_mem_of_add_nil
-- name    : GlobalTheory.GenEigen.mem_of_add_nil
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T00:25:45.488084+00:00
-- url     : https://prove2.me/theorems/57248dcc-e99d-4c61-9677-43d566c35d8e
-- title:
--   Gen Eigen: mem of add nil
-- statement:
--   The Gen Eigen construction uses the mem of add nil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/EigenvectorOfGeneralizedEigenUnramified.lean#L9-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/EigenvectorOfGeneralizedEigenUnramified.lean#L9-L26

import Mathlib
import Definitions.hex_fd.hex_d5.Def_Formalism_LocalToGlobal_CharacterGerms_GeNatCast
import Definitions.hex_d2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EigenvectorOfGeneralizedEigenUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Formalism.L2.FormalSeriesBounds
open GlobalTheory GlobalTheory.GenEigen

theorem GlobalTheory.GenEigen.mem_of_add_nil {B : Type*} [CommRing B] (J : Ideal B) (u N y : B)
    (hu : ∀ b, u * b ∈ J → b ∈ J) (k : ℕ) (hN : N ^ k ∈ J) (h : (u + N) * y ∈ J) : y ∈ J := by sorry
