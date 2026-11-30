-- Prove2me | Theorems.hex_a8.hex_f7.Thm_GlobalTheory_LowestVectorDegree_isFdeg_fdegOf_of_isDS
-- name    : GlobalTheory.LowestVectorDegree.isFdeg_fdegOf_of_isDS
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:40:37.797343+00:00
-- url     : https://prove2.me/theorems/a8f7e68b-1181-5a44-add1-2e20249db494
-- title:
--   Lowest Vector Degree: is Fdeg fdeg Of of is DS
-- statement:
--   The Lowest Vector Degree construction uses the is Fdeg fdeg Of of is DS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsFdegFdegOfOfIsDS.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsFdegFdegOfOfIsDS.lean#L30-L39

import Mathlib
import Definitions.hex_e0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFdegSmulOfIsDS
import Definitions.hex_e6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFdegFdegOfOfIsDS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S
open GlobalTheory GlobalTheory.LowestVectorDegree

theorem GlobalTheory.LowestVectorDegree.isFdeg_fdegOf_of_isDS {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsDS ε lam σ) {w : H}
    (hw : ‖w‖ = 1) : IsFdeg (Formalism.REAL.muG ε) σ (fdegOf (Formalism.REAL.muG ε) σ w) := by sorry
