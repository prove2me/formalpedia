-- Prove2me | Theorems.hex_b3.hex_cf.Thm_GlobalTheory_FontaineFullyFaithful_tensor_map_eq
-- name    : GlobalTheory.FontaineFullyFaithful.tensor_map_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:29:35.279131+00:00
-- url     : https://prove2.me/theorems/b3cfbe30-053a-54b0-a59c-32e90dc9937b
-- title:
--   Fontaine Fully Faithful: tensor map eq
-- statement:
--   The Fontaine Fully Faithful construction uses the tensor map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachFunctorFullyFaithful.lean#L48-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachFunctorFullyFaithful.lean#L48-L61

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

theorem GlobalTheory.FontaineFullyFaithful.tensor_map_eq {O R M N : Type} [CommRing O] [CommRing R] [Algebra O R] [AddCommGroup M]
    [Module O M] [AddCommGroup N] [Module O N] (g F0 : M →ₗ[O] N) (ft : R ⊗[O] M →ₗ[R] R ⊗[O] N)
    (hF0 : ∀ m, (1 : R) ⊗ₜ[O] F0 m = ft ((1 : R) ⊗ₜ[O] m)) (hg : ∀ m, g m = F0 m) (y : R ⊗[O] M) :
    TensorProduct.map (LinearMap.id : R →ₗ[O] R) g y = ft y := by sorry
