-- Prove2me | Theorems.hex_7c.hex_f8.Thm_Formalism_IndefR_CxPass_LevelOperators_opV_sum_single
-- name    : Formalism.IndefR.CxPass.LevelOperators.opV_sum_single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:26:15.016422+00:00
-- url     : https://prove2.me/theorems/7cf8168d-d0e9-59d2-9ec9-87e4f0523f99
-- title:
--   Level Operators: op V sum single
-- statement:
--   The Level Operators construction uses the op V sum single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LiftGoodPartComplexEqRange.lean#L83-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LiftGoodPartComplexEqRange.lean#L83-L90

import Mathlib
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_5d.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPass
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_89.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfRangeAdjoint
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open Formalism.IndefR.CxPass.LevelOperators
variable {K : Type} [Field K] {G : Type} [Group G] [Fintype G]
  {F : Type} [AddCommGroup F] [Module K F]

theorem Formalism.IndefR.CxPass.LevelOperators.opV_sum_single (σ : K →+* ℂ) {M : Type} [AddCommGroup M] [Module ℂ M] (T : G → M →ₗ[ℂ] M) {ι : Type}
    (s : Finset ι) (f : ι → G) (c : ι → K) :
    opV σ T (∑ i ∈ s, MonoidAlgebra.single (f i) (c i)) = ∑ i ∈ s, σ (c i) • T (f i) := by sorry
