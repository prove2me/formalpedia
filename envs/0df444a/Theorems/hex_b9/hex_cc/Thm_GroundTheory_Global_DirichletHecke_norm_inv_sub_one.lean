-- Prove2me | Theorems.hex_b9.hex_cc.Thm_GroundTheory_Global_DirichletHecke_norm_inv_sub_one
-- name    : GroundTheory.Global.DirichletHecke.norm_inv_sub_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:58:07.241509+00:00
-- url     : https://prove2.me/theorems/b9cc0e19-f013-5c17-b150-821f030e3918
-- title:
--   Dirichlet Hecke: norm inv sub one
-- statement:
--   The Dirichlet Hecke construction uses the norm inv sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticDirichletConductor.lean#L87-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticDirichletConductor.lean#L87-L90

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
variable {p : ℕ} [Fact p.Prime]

theorem GroundTheory.Global.DirichletHecke.norm_inv_sub_one {x : ℚ_[p]} (hx : ‖x‖ = 1) : ‖x⁻¹ - 1‖ = ‖x - 1‖ := by sorry
