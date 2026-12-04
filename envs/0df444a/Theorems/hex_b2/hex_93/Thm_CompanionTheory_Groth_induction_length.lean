-- Prove2me | Theorems.hex_b2.hex_93.Thm_CompanionTheory_Groth_induction_length
-- name    : CompanionTheory.Groth.induction_length
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:43:25.237523+00:00
-- url     : https://prove2.me/theorems/b293cbf2-0648-5044-9e51-6a61f91b0098
-- title:
--   Groth: induction length
-- statement:
--   The Groth construction uses the induction length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/ClassProductIrreducibleLeft.lean#L136-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/ClassProductIrreducibleLeft.lean#L136-L179

import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_16.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductHasFiniteLengthGL
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Mathlib
import Definitions.hex_3c.hex_47.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ZelevinskyClassification_ZelevinskySegments_SegDefs
import Definitions.hex_2a.hex_e9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SocleOfMultiplicityOne
import Definitions.hex_42.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentRepSplitIntertwiner
import Definitions.hex_6b.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_BernsteinZelevinskyFiniteness
import Definitions.hex_ad.hex_87.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ClassProductIrreducibleLeft
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem CompanionTheory.Groth.induction_length (P : ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y], Representation ℂ G Y → Prop)
    (hzero : ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] [Subsingleton Y] (σ : Representation ℂ G Y), P Y σ)
    (hirr : ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (σ : Representation ℂ G Y), IsSmooth σ →
      σ.IsIrreducible → P Y σ)
    (hses : ∀ (A B C : Type) [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup C]
      [Module ℂ C] (α : Representation ℂ G A) (β : Representation ℂ G B) (γ : Representation ℂ G C)
      (i : α.IntertwiningMap β) (q : β.IntertwiningMap γ), Function.Injective i → Function.Surjective q →
      Function.Exact i q → IsSmooth β → HasFiniteLength β → P A α → P C γ → P B β)
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (hs : IsSmooth ρ)
    (hf : HasFiniteLength ρ) : P V ρ := by sorry
