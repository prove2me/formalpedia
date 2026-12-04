-- Prove2me | Theorems.hex_4f.hex_64.Thm_GroundTheory_Global_DirichletHecke_heckeCharacter_apply
-- name    : GroundTheory.Global.DirichletHecke.heckeCharacter_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:16:33.961578+00:00
-- url     : https://prove2.me/theorems/4f641025-8466-5756-b25a-f0fa873e3886
-- title:
--   Dirichlet Hecke: hecke Character apply
-- statement:
--   The Dirichlet Hecke construction uses the hecke Character apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHeckeDefs.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHeckeDefs.lean#L62-L64

import Mathlib
import Definitions.hex_33.hex_15.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalContinuous
import Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
import Definitions.hex_b5.hex_6f.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeDefs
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

theorem GroundTheory.Global.DirichletHecke.heckeCharacter_apply (x : IdeleClassGroup ℚ) :
    heckeCharacter χ x = galoisCharacter χ (reciprocityMap x) := by sorry
