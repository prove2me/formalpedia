-- Prove2me | Theorems.hex_ba.hex_a8.Thm_GlobalTheory_KZ_PolAct_act_mem_pol
-- name    : GlobalTheory.KZ.PolAct.act_mem_pol
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:31:21.796153+00:00
-- url     : https://prove2.me/theorems/baa88878-bfd5-4907-a42a-fed3dc1244cb
-- title:
--   Pol Act: act mem pol
-- statement:
--   The Pol Act construction uses the act mem pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntMatrixActionMemHomogeneousPolyFunctions.lean#L141-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntMatrixActionMemHomogeneousPolyFunctions.lean#L141-L150

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixActionMemHomogeneousPolyFunctions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.PolAct
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
open scoped MatrixGroups TensorProduct
open Matrix
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem GlobalTheory.KZ.PolAct.act_mem_pol {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    {ε : Ω →+* ℂ} (X : _root_.GlobalTheory.KZ.Tower Ω ε) (l w : ℕ) [Fact l.Prime]
    (m : Matrix (Fin 2) (Fin 2) ℤ)
    (h : ∀ a ∈ X.A l, X.kmap l
      (X.sl (_root_.GlobalTheory.KZ.toGQ m)).toRingEquiv a ∈ X.A l) :
    ∀ b ∈ X.Pol l w,
      X.act l m b ∈
        X.Pol l w := by sorry
