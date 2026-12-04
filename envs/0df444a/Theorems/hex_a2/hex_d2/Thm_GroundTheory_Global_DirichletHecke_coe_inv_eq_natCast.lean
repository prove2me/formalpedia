-- Prove2me | Theorems.hex_a2.hex_d2.Thm_GroundTheory_Global_DirichletHecke_coe_inv_eq_natCast
-- name    : GroundTheory.Global.DirichletHecke.coe_inv_eq_natCast
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:44:27.926282+00:00
-- url     : https://prove2.me/theorems/a2d2eac6-dd5e-5f33-aa03-d844de31dbbc
-- title:
--   Dirichlet Hecke: coe inv eq nat Cast
-- statement:
--   The Dirichlet Hecke construction uses the coe inv eq nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHeckeLocal.lean#L209-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHeckeLocal.lean#L209-L216

import Mathlib
import Definitions.hex_b5.hex_6f.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeDefs
import Definitions.hex_28.hex_8e.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeLocal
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
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

theorem GroundTheory.Global.DirichletHecke.coe_inv_eq_natCast {p : ℕ} [Fact p.Prime] {u : ℤ_[p]ˣ} {m : ℕ} (hm : (m : ℚ_[p]) ≠ 0)
    (h : ((u : ℤ_[p]) : ℚ_[p]) = (m : ℚ_[p])⁻¹) : ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = m := by sorry
