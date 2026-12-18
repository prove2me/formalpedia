-- Prove2me | Theorems.hex_66.hex_05.Thm_GlobalTheory_BplusDescent_sum_sum_mul_of_split
-- name    : GlobalTheory.BplusDescent.sum_sum_mul_of_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:19:21.940822+00:00
-- url     : https://prove2.me/theorems/6605befc-ab1a-5154-a27c-0ec03d1fadac
-- title:
--   Bplus Descent: sum sum mul of split
-- statement:
--   The Bplus Descent construction uses the sum sum mul of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDescendsToSubfield.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDescendsToSubfield.lean#L15-L25

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_df.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRingOver
import Definitions.hex_94.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitsTop
import Definitions.hex_9f.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDescendsToSubfield
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.PerfdLat GlobalTheory.Published GlobalTheory.GroupBplus GlobalTheory.BplusDescent
open GlobalTheory GlobalTheory.BplusDescent

theorem GlobalTheory.BplusDescent.sum_sum_mul_of_split {K : Type} [CommRing K] {h n : ℕ} (G S : Fin n → Fin h → K)
    (hGS : ∀ i i' : Fin h, ∑ k, G k i * S k i' = if i = i' then 1 else 0) (w : Fin h → K) (i : Fin h) :
    ∑ k, (∑ i', S k i' * w i') * G k i = w i := by sorry
