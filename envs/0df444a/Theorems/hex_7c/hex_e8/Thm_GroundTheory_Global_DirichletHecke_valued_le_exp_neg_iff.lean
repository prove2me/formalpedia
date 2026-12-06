-- Prove2me | Theorems.hex_7c.hex_e8.Thm_GroundTheory_Global_DirichletHecke_valued_le_exp_neg_iff
-- name    : GroundTheory.Global.DirichletHecke.valued_le_exp_neg_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:47:55.039218+00:00
-- url     : https://prove2.me/theorems/7ce8ec93-b6e0-5dca-b509-2ba256bff38e
-- title:
--   Dirichlet Hecke: valued le exp neg iff
-- statement:
--   The Dirichlet Hecke construction uses the valued le exp neg iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticDirichletConductor.lean#L32-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticDirichletConductor.lean#L32-L58

import Mathlib
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {v : HeightOneSpectrum (𝓞 ℚ)}

theorem GroundTheory.Global.DirichletHecke.valued_le_exp_neg_iff (x : v.adicCompletion ℚ) (n : ℕ) :
    Valued.v x ≤ exp (-(n : ℤ)) ↔ ‖padicRingEquiv v x‖ ≤ ((prime v : ℝ) ^ n)⁻¹ := by sorry
