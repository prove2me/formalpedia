-- Prove2me | Theorems.hex_d8.hex_70.Thm_CompanionTheory_Groth_class_additive_exact
-- name    : CompanionTheory.Groth.class_additive_exact
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:45:11.256256+00:00
-- url     : https://prove2.me/theorems/d870cbbd-76bf-5684-a909-9e23ef73b791
-- title:
--   Groth: class additive exact
-- statement:
--   The Groth construction uses the class additive exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/ClassProductIrreducibleLeft.lean#L117-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/ClassProductIrreducibleLeft.lean#L117-L124

import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_16.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductHasFiniteLengthGL
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Mathlib
import Definitions.hex_3c.hex_47.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ZelevinskyClassification_ZelevinskySegments_SegDefs
import Definitions.hex_2a.hex_e9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SocleOfMultiplicityOne
import Definitions.hex_42.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentRepSplitIntertwiner
import Definitions.hex_6b.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_BernsteinZelevinskyFiniteness
import Definitions.hex_ad.hex_87.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ClassProductIrreducibleLeft
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false
open CompanionTheory CompanionTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {N : ℕ} {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

theorem CompanionTheory.Groth.class_additive_exact {α : Representation ℂ (GL (Fin N) k) U} {β : Representation ℂ (GL (Fin N) k) V}
    {γ : Representation ℂ (GL (Fin N) k) W} (i : α.IntertwiningMap β) (q : β.IntertwiningMap γ)
    (hi : Function.Injective i) (hq : Function.Surjective q) (he : Function.Exact i q)
    (h : HasFiniteLength β) : cl0 β = cl0 α + cl0 γ := by sorry
