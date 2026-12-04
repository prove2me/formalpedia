-- Prove2me | Theorems.hex_6a.hex_d7.Thm_GroundTheory_Global_DirichletHecke_coeff_span_natCast
-- name    : GroundTheory.Global.DirichletHecke.coeff_span_natCast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:28:16.73849+00:00
-- url     : https://prove2.me/theorems/6ad71642-7aa5-5606-93a1-f7cb2386518c
-- title:
--   Dirichlet Hecke: coeff span nat Cast
-- statement:
--   The Dirichlet Hecke construction uses the coeff span nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHecke.lean#L53-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHecke.lean#L53-L67

import Mathlib
import Definitions.hex_28.hex_8e.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeLocal
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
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
open IsDedekindDomain NumberField IdeleGroup Topology Filter
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

theorem GroundTheory.Global.DirichletHecke.coeff_span_natCast (hχ : χ.IsPrimitive) {n : ℕ} (hn : n ≠ 0) :
    (heckeCharacter χ).coeff (Ideal.span {(n : 𝓞 ℚ)}) = χ n := by sorry
