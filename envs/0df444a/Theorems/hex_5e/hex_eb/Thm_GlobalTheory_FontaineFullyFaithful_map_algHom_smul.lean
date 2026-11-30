-- Prove2me | Theorems.hex_5e.hex_eb.Thm_GlobalTheory_FontaineFullyFaithful_map_algHom_smul
-- name    : GlobalTheory.FontaineFullyFaithful.map_algHom_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:37:26.312777+00:00
-- url     : https://prove2.me/theorems/5eebc573-e55d-50dc-9691-a620e46aa388
-- title:
--   Fontaine Fully Faithful: map alg Hom smul
-- statement:
--   The Fontaine Fully Faithful construction uses the map alg Hom smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachFunctorFullyFaithful.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachFunctorFullyFaithful.lean#L11-L17

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_74.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFunctorFullyFaithful
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.FontaineFullyFaithful

theorem GlobalTheory.FontaineFullyFaithful.map_algHom_smul {O R M N : Type} [CommRing O] [CommRing R] [Algebra O R] [AddCommGroup M] [Module O M]
    [AddCommGroup N] [Module O N] (σ : R →ₐ[O] R) (g : M →ₗ[O] N) (r : R) (y : R ⊗[O] M) :
    TensorProduct.map σ.toLinearMap g (r • y) = σ r • TensorProduct.map σ.toLinearMap g y := by sorry
