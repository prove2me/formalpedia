-- Prove2me | Theorems.hex_a2.hex_ac.Thm_P2M_GlobalTheory_FontaineFullyFaithful_exists_fixed_lift__d37297d641f7
-- name    : P2M_GlobalTheory_FontaineFullyFaithful_exists_fixed_lift__d37297d641f7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:12:16.28134+00:00
-- url     : https://prove2.me/theorems/a2acd954-5941-563a-9fb7-f94980e86d4c
-- title:
--   P2 M Global Theory Fontaine Fully Faithful exists fixed lift  d37297d641f7: P2 M Global Theory Fontaine Fully Faithful exists fixed lift  d37297d641f7
-- statement:
--   The P2 M Global Theory Fontaine Fully Faithful exists fixed lift  d37297d641f7 construction uses the P2 M Global Theory Fontaine Fully Faithful exists fixed lift  d37297d641f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachFunctorFullyFaithful.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachFunctorFullyFaithful.lean#L41-L46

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

theorem P2M_GlobalTheory_FontaineFullyFaithful_exists_fixed_lift__d37297d641f7 {O R M N : Type} [CommRing O] [CommRing R] [Algebra O R] [AddCommGroup M]
    [Module O M] [AddCommGroup N] [Module O N] (ft : R ⊗[O] M →ₗ[R] R ⊗[O] N)
    (hinj : Function.Injective (fun n : N => (1 : R) ⊗ₜ[O] n))
    (hg : ∀ m : M, ∃ n, ft ((1 : R) ⊗ₜ[O] m) = (1 : R) ⊗ₜ[O] n) :
    ∃ F0 : M →ₗ[O] N, ∀ m, (1 : R) ⊗ₜ[O] F0 m = ft ((1 : R) ⊗ₜ[O] m) := by sorry

alias «GlobalTheory».«FontaineFullyFaithful».«exists_fixed_lift'» := P2M_GlobalTheory_FontaineFullyFaithful_exists_fixed_lift__d37297d641f7
