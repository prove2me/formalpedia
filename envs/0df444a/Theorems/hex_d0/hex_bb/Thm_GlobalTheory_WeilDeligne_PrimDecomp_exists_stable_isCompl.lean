-- Prove2me | Theorems.hex_d0.hex_bb.Thm_GlobalTheory_WeilDeligne_PrimDecomp_exists_stable_isCompl
-- name    : GlobalTheory.WeilDeligne.PrimDecomp.exists_stable_isCompl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:13:37.07243+00:00
-- url     : https://prove2.me/theorems/d0bb54a7-8857-50a3-90e6-64664bd4b673
-- title:
--   Prim Decomp: exists stable is Compl
-- statement:
--   The Prim Decomp construction uses the exists stable is Compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsStableIsCompl.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsStableIsCompl.lean#L9-L15

import Mathlib
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictHomApply
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_b8.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilDeligneSemisimple
import Definitions.hex_72.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStableIsCompl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp GlobalTheory.LocLanglands
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp

theorem GlobalTheory.WeilDeligne.PrimDecomp.exists_stable_isCompl : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (a : WDRep h V) (S : Submodule ℂ V), (∀ σ, ∀ v ∈ S, a.ρ σ v ∈ S) → ∃ T : Submodule ℂ V, IsCompl S T ∧ ∀ σ, ∀ v ∈ T, a.ρ σ v ∈ T := by sorry
