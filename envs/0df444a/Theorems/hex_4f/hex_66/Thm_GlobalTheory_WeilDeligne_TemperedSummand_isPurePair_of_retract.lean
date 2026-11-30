-- Prove2me | Theorems.hex_4f.hex_66.Thm_GlobalTheory_WeilDeligne_TemperedSummand_isPurePair_of_retract
-- name    : GlobalTheory.WeilDeligne.TemperedSummand.isPurePair_of_retract
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:54:25.747166+00:00
-- url     : https://prove2.me/theorems/4f66f696-21b1-500d-bb3d-e6c98ae19987
-- title:
--   Tempered Summand: is Pure Pair of retract
-- statement:
--   The Tempered Summand construction uses the is Pure Pair of retract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TemperedOfTemperedLpSum.lean#L16-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TemperedOfTemperedLpSum.lean#L16-L37

import Mathlib
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictHomApply
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_c2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TemperedOfTemperedLpSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp GlobalTheory.LocLanglands
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.TemperedSummand

theorem GlobalTheory.WeilDeligne.TemperedSummand.isPurePair_of_retract {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
    [Module ℂ V'] {q : ℝ} {f N : Module.End ℂ V} {g M : Module.End ℂ V'} (s : V' →ₗ[ℂ] V)
    (p : V →ₗ[ℂ] V') (hps : ∀ v, p (s v) = v) (hsf : ∀ v, s (g v) = f (s v))
    (hsN : ∀ v, s (M v) = N (s v)) (hpf : ∀ v, p (f v) = g (p v)) (hpN : ∀ v, p (N v) = M (p v))
    (hp : IsPurePair q f N) : IsPurePair q g M := by sorry
