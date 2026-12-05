-- Prove2me | Theorems.hex_99.hex_4a.Thm_GroundTheory_Global_DirichletHecke_span_natCast_dvd_span_iff
-- name    : GroundTheory.Global.DirichletHecke.span_natCast_dvd_span_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:47:43.848494+00:00
-- url     : https://prove2.me/theorems/994a6e1e-8b8c-55ce-904b-08adba3908b7
-- title:
--   Dirichlet Hecke: span nat Cast dvd span iff
-- statement:
--   The Dirichlet Hecke construction uses the span nat Cast dvd span iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticDirichletConductor.lean#L270-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticDirichletConductor.lean#L270-L273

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

theorem GroundTheory.Global.DirichletHecke.span_natCast_dvd_span_iff (m n : ℕ) :
    Ideal.span {(m : 𝓞 ℚ)} ∣ Ideal.span {(n : 𝓞 ℚ)} ↔ m ∣ n := by sorry
