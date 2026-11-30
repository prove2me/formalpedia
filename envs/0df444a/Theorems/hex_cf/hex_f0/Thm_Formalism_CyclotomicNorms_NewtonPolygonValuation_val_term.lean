-- Prove2me | Theorems.hex_cf.hex_f0.Thm_Formalism_CyclotomicNorms_NewtonPolygonValuation_val_term
-- name    : Formalism.CyclotomicNorms.NewtonPolygonValuation.val_term
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T13:55:09.263509+00:00
-- url     : https://prove2.me/theorems/cff0cd5c-35ec-49e7-b6bb-5c5f62618778
-- title:
--   Newton Polygon Valuation: val term
-- statement:
--   The Newton Polygon Valuation construction uses the val term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CyclotomicNorms/NonsquarefreeBounds/Newton.lean#L102-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CyclotomicNorms/NonsquarefreeBounds/Newton.lean#L102-L104

import Definitions.hex_92.hex_fa.Def_Formalism_CyclotomicNorms_StatementA
import Definitions.hex_98.hex_df.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_Newton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open Formalism Formalism.CyclotomicNorms
open Formalism.CyclotomicNorms.NewtonPolygonValuation
variable {L : Type} [Field L] (v : AddValuation L (WithTop ℝ))

theorem Formalism.CyclotomicNorms.NewtonPolygonValuation.val_term {x : L} {s : ℝ} (hx : v x = wt s) (a : L) (i : ℕ) :
    v (a * x ^ i) = v a + wt (i * s) := by sorry
