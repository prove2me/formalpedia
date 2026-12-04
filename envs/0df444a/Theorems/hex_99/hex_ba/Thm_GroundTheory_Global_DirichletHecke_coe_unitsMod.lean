-- Prove2me | Theorems.hex_99.hex_ba.Thm_GroundTheory_Global_DirichletHecke_coe_unitsMod
-- name    : GroundTheory.Global.DirichletHecke.coe_unitsMod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:16:09.610663+00:00
-- url     : https://prove2.me/theorems/99ba12f9-8291-5002-b28c-67e7d5622cd8
-- title:
--   Dirichlet Hecke: coe units Mod
-- statement:
--   The Dirichlet Hecke construction uses the coe units Mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHeckeDefs.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHeckeDefs.lean#L24-L26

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

theorem GroundTheory.Global.DirichletHecke.coe_unitsMod (u : ℤ̂ˣ) :
    ((unitsMod N u : (ZMod N)ˣ) : ZMod N) = ProfiniteInteger.proj (modulus N) (u : ℤ̂) := by sorry
