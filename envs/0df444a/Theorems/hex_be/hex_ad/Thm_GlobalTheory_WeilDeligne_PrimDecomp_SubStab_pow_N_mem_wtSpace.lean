-- Prove2me | Theorems.hex_be.hex_ad.Thm_GlobalTheory_WeilDeligne_PrimDecomp_SubStab_pow_N_mem_wtSpace
-- name    : GlobalTheory.WeilDeligne.PrimDecomp.SubStab.pow_N_mem_wtSpace
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:48:53.433526+00:00
-- url     : https://prove2.me/theorems/beadefc3-ded0-5d5a-981c-2ed6bbbafc96
-- title:
--   Sub Stab: pow N mem wt Space
-- statement:
--   The Sub Stab construction uses the pow N mem wt Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightFiltrationStrandDecomposition.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeightFiltrationStrandDecomposition.lean#L30-L38

import Mathlib
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictHomApply
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_c7.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightFiltrationStrandDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp GlobalTheory.LocLanglands
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp GlobalTheory.WeilDeligne.PrimDecomp.SubStab
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem GlobalTheory.WeilDeligne.PrimDecomp.SubStab.pow_N_mem_wtSpace (a : WDRep h V)
    (hN : ∀ (k : ℤ), ∀ v ∈ wtSpace a k, a.N v ∈ wtSpace a (k + 2)) (j : ℕ) (k : ℤ) (v : V)
    (hv : v ∈ wtSpace a k) : (a.N ^ j) v ∈ wtSpace a (k + 2 * (j : ℤ)) := by sorry
