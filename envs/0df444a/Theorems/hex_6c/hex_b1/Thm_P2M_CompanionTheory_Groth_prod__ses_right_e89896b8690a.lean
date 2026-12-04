-- Prove2me | Theorems.hex_6c.hex_b1.Thm_P2M_CompanionTheory_Groth_prod__ses_right_e89896b8690a
-- name    : P2M_CompanionTheory_Groth_prod__ses_right_e89896b8690a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:04:55.994398+00:00
-- url     : https://prove2.me/theorems/6cb1131a-c4fe-5989-8058-13ef7daecec8
-- title:
--   P2 M Companion Theory Groth prod  ses right e89896b8690a: P2 M Companion Theory Groth prod  ses right e89896b8690a
-- statement:
--   The P2 M Companion Theory Groth prod  ses right e89896b8690a construction uses the P2 M Companion Theory Groth prod  ses right e89896b8690a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/ClassProductIrreducibleLeft.lean#L242-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/ClassProductIrreducibleLeft.lean#L242-L258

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
variable {r t : ℕ}

theorem P2M_CompanionTheory_Groth_prod__ses_right_e89896b8690a {X A B C : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C] (ρ : Representation ℂ (GL (Fin r) k) X)
    {α : Representation ℂ (GL (Fin t) k) A} {β : Representation ℂ (GL (Fin t) k) B}
    {γ : Representation ℂ (GL (Fin t) k) C}
    (i : α.IntertwiningMap β) (q : β.IntertwiningMap γ) (hi : Function.Injective i)
    (hq : Function.Surjective q) (he : Function.Exact i q) (hρ : IsSmooth ρ) (hβ : IsSmooth β) :
    ∃ (I : (prod₂ ρ α).IntertwiningMap (prod₂ ρ β)) (Q : (prod₂ ρ β).IntertwiningMap (prod₂ ρ γ)),
      Function.Injective I ∧ Function.Surjective Q ∧ Function.Exact I Q := by sorry

alias «CompanionTheory».«Groth».«prod₂_ses_right» := P2M_CompanionTheory_Groth_prod__ses_right_e89896b8690a
