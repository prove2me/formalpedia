-- Prove2me | Theorems.hex_9f.hex_3a.Thm_GlobalTheory_RegSS_MatBd_toMat_assoc_inclE
-- name    : GlobalTheory.RegSS.MatBd.toMat_assoc_inclE
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T07:04:26.955688+00:00
-- url     : https://prove2.me/theorems/9f3a4842-e870-4306-9df4-4960538adee2
-- title:
--   Mat Bd: to Mat assoc incl E
-- statement:
--   The Mat Bd construction uses the to Mat assoc incl E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CentraliserPointsBoundedOfNormOneBounded.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CentraliserPointsBoundedOfNormOneBounded.lean#L56-L62

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_6c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentraliserPointsBoundedOfNormOneBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG NumberField GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.MatBd
variable {F E : Type} [Field F] [CommRing E] [Algebra F E] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.RegSS.MatBd.toMat_assoc_inclE (σ : E →ₐ[F] E) (J γ : Matrix n n E) (R : Type) [CommRing R]
    [Algebra F R] (β : plusAlg σ J γ ⊗[F] E) :
    toMat σ J γ R (Algebra.TensorProduct.assoc F F F (plusAlg σ J γ) E R (inclE (F := F) R β)) =
      (plusTensor σ J γ β : Matrix n n E).map (inclE (F := F) R) := by sorry
