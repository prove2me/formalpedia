-- Prove2me | Theorems.hex_6b.hex_ff.Thm_UpperTheory_V_Pa_Lev_spLoc
-- name    : UpperTheory.V.Pa.Lev.spLoc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:34:28.165144+00:00
-- url     : https://prove2.me/theorems/6bff0a63-0f78-550b-8a6f-054bbc365f62
-- title:
--   Lev: sp Loc
-- statement:
--   The Lev construction uses the sp Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/NilpotentLevelLowering/SpLocIdem.lean#L332-L370
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/NilpotentLevelLowering/SpLocIdem.lean#L332-L370

import Definitions.hex_aa.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_ActUVariableEqPow
import Definitions.hex_da.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MSpBasis
import Definitions.hex_04.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_LocFactor
import Definitions.hex_c2.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_TnAlgMapSmulMem
import Definitions.hex_05.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoEvLow
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_46.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpRoots
import Definitions.hex_81.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_SpLocIdem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N ValuativeRel IsLocalRing
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil
open UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Hi UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Lev
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.V.Pa.Lev.spLoc :
    ∀ (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] (B M : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [IsAdicComplete (maximalIdeal B) B] [Algebra Λ B] [IsLocalHom (algebraMap Λ B)] [AddCommGroup M] [Module B M] [Module Λ M] [IsScalarTower Λ B M] [Module.Finite Λ M] (q n : ℕ) (P : Fin q → Polynomial B) (ut : Fin q → Fin n → B), (∀ j, (P j).Monic) → (∀ j, (P j).natDegree = n) → ∃ π : MSplitAlg P n →ₐ[B] Sp P ut, (∀ j i, π (MSplitAlg.root P n j i) = Sp.u P ut j i) ∧ Function.Surjective π ∧ ∃ e : MSplitAlg P n, IsIdempotentElem e ∧ RingHom.ker π = Ideal.span {1 - e} ∧ ∀ z : MSplitAlg P n ⊗[B] M, e • z = z ↔ ∀ j i (k : ℕ), ∃ d : ℕ, (MSplitAlg.root P n j i - algebraMap B _ (ut j i)) ^ d • z ∈ ((maximalIdeal Λ ^ k).map (algebraMap Λ B) • ⊤ : Submodule B (MSplitAlg P n ⊗[B] M)) := by sorry
