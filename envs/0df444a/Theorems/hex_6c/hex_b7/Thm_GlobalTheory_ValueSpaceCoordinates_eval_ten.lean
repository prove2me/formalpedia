-- Prove2me | Theorems.hex_6c.hex_b7.Thm_GlobalTheory_ValueSpaceCoordinates_eval_ten
-- name    : GlobalTheory.ValueSpaceCoordinates.eval_ten
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:18:49.470023+00:00
-- url     : https://prove2.me/theorems/6cb7cfe7-8b13-5668-b7c3-86e4ce0441f3
-- title:
--   Value Space Coordinates: eval ten
-- statement:
--   The Value Space Coordinates construction uses the eval ten property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MapFnOfEqValC.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MapFnOfEqValC.lean#L39-L47

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_5c.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapFnOfEqValC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.Forms Formalism.UG Matrix NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
open GlobalTheory GlobalTheory.ValueSpaceCoordinates

theorem GlobalTheory.ValueSpaceCoordinates.eval_ten {ι : Type} [Fintype ι] {n : ℕ} (x : ι → Matrix (Fin n) (Fin n) ℂ)
    (f : ι → MvPolynomial (Fin n × Fin n) ℂ) :
    MvPolynomial.eval (fun v : ι × Fin n × Fin n => x v.1 v.2.1 v.2.2) (ten f) =
      ∏ τ, MvPolynomial.eval (fun v : Fin n × Fin n => x τ v.1 v.2) (f τ) := by sorry
