-- Prove2me | Theorems.hex_da.hex_74.Thm_P2M_LateralTheory_E_ChernCocycleFaceFormulas__2_eq_0c83139a78ce
-- name    : P2M_LateralTheory_E_ChernCocycleFaceFormulas__2_eq_0c83139a78ce
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:53:48.591161+00:00
-- url     : https://prove2.me/theorems/da74bac8-4012-5c68-946d-9163db3ae36f
-- title:
--   P2 M Lateral Theory E Chern Cocycle Face Formulas  2 eq 0c83139a78ce: P2 M Lateral Theory E Chern Cocycle Face Formulas  2 eq 0c83139a78ce
-- statement:
--   The P2 M Lateral Theory E Chern Cocycle Face Formulas  2 eq 0c83139a78ce construction uses the P2 M Lateral Theory E Chern Cocycle Face Formulas  2 eq 0c83139a78ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassCocycleSecond.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassCocycleSecond.lean#L12-L14

import Definitions.hex_89.hex_cc.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassEvaluation
import Definitions.hex_31.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassCocycleSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ChernCocycleFaceFormulas

theorem P2M_LateralTheory_E_ChernCocycleFaceFormulas__2_eq_0c83139a78ce : (SimplexCategory.δ (2 : Fin 3) : SimplexCategory.mk 1 ⟶ SimplexCategory.mk 2) =
    SimplexCategory.subinterval 0 1 (by omega) := by sorry

alias «LateralTheory».«E».«ChernCocycleFaceFormulas».«δ2_eq» := P2M_LateralTheory_E_ChernCocycleFaceFormulas__2_eq_0c83139a78ce
