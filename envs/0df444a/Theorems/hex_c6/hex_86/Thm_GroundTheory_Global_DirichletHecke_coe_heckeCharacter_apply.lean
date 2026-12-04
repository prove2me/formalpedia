-- Prove2me | Theorems.hex_c6.hex_86.Thm_GroundTheory_Global_DirichletHecke_coe_heckeCharacter_apply
-- name    : GroundTheory.Global.DirichletHecke.coe_heckeCharacter_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:14:41.985014+00:00
-- url     : https://prove2.me/theorems/c686aa87-04a9-5f95-a034-cc30bc1b77ae
-- title:
--   Dirichlet Hecke: coe hecke Character apply
-- statement:
--   The Dirichlet Hecke construction uses the coe hecke Character apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHeckeDefs.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHeckeDefs.lean#L66-L68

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

theorem GroundTheory.Global.DirichletHecke.coe_heckeCharacter_apply (x : IdeleClassGroup ℚ) :
    (heckeCharacter χ x : ℂ) = χ (ProfiniteInteger.proj (modulus N) ((unitPart x)⁻¹ : ℤ̂ˣ)) := by sorry
