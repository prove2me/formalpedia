-- Prove2me | Theorems.hex_6e.hex_2f.Thm_GlobalTheory_CoeffBC_map_comm
-- name    : GlobalTheory.CoeffBC.map_comm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T17:54:43.92882+00:00
-- url     : https://prove2.me/theorems/6e2fbedd-7311-5a52-b868-34189389350a
-- title:
--   Coeff BC: map comm
-- statement:
--   The Coeff BC construction uses the map comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankPeriodFunctorCoeffBaseChange.lean#L168-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankPeriodFunctorCoeffBaseChange.lean#L168-L178

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_fb.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankPeriodFunctorCoeffBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.CoeffBC
variable {L L' : Type} [Field L] [Field L'] [Algebra L L'] {ι : Type} [Fintype ι] [DecidableEq ι]
  {M M' : Type} [AddCommGroup M] [Module L M] [AddCommGroup M'] [Module L' M'] [Module L M']
  {N N' : Type} [AddCommGroup N] [Module L N] [AddCommGroup N'] [Module L' N'] [Module L N']
variable {u : ι → L'} {J : M →ₗ[L] M'} {π : ι → M' →ₗ[L] M}
  {JN : N →ₗ[L] N'} {πN : ι → N' →ₗ[L] N}

theorem GlobalTheory.CoeffBC.map_comm {Q : Type} [Field Q] [Algebra Q L] [Algebra Q L'] [Module Q M] [Module Q M']
    [IsScalarTower Q L M] [IsScalarTower Q L M'] [IsScalarTower Q L' M']
    {C D : Type} [AddCommGroup C] [Module Q C] [AddCommGroup D] [Module Q D]
    (f : M →ₗ[L] M) (f' : M' →ₗ[L'] M') (hf : ∀ m, f' (J m) = J (f m)) (φ : C →ₗ[Q] D)
    (y : M ⊗[Q] C) :
    AlgebraTensorModule.map f' φ (AlgebraTensorModule.map J (LinearMap.id : C →ₗ[Q] C) y) =
      AlgebraTensorModule.map J (LinearMap.id : D →ₗ[Q] D) (AlgebraTensorModule.map f φ y) := by sorry
