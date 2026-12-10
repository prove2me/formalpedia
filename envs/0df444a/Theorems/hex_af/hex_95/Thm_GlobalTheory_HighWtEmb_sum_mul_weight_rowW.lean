-- Prove2me | Theorems.hex_af.hex_95.Thm_GlobalTheory_HighWtEmb_sum_mul_weight_rowW
-- name    : GlobalTheory.HighWtEmb.sum_mul_weight_rowW
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T13:22:23.940112+00:00
-- url     : https://prove2.me/theorems/af953073-3dd8-56f9-8051-cf402bceb497
-- title:
--   High Wt Emb: sum mul weight row W
-- statement:
--   The High Wt Emb construction uses the sum mul weight row W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoefHomGenHomMonomial.lean#L145-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoefHomGenHomMonomial.lean#L145-L151

import Mathlib
import Definitions.hex_75.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSub
import Definitions.hex_0f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjector
import Definitions.hex_15.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefHomGenHomMonomial
import Theorems.hex_26.hex_31.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_weight
import Theorems.hex_e3.hex_59.Thm_GlobalTheory_MulSplit_Descends_weight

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
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.HighWt
open GlobalTheory GlobalTheory.HighWtEmb
variable (O : Type) [CommRing O] (N : ℕ)

theorem GlobalTheory.HighWtEmb.sum_mul_weight_rowW (c : Fin N → ℕ) (m : Fin N × Fin N →₀ ℕ) :
    ∑ a, c a * Finsupp.weight (rowW N N) m a = ∑ v, c v.1 * m v := by sorry
