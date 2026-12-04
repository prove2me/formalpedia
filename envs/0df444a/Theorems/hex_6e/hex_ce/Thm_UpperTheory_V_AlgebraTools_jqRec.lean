-- Prove2me | Theorems.hex_6e.hex_ce.Thm_UpperTheory_V_AlgebraTools_jqRec
-- name    : UpperTheory.V.AlgebraTools.jqRec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:22:18.779702+00:00
-- url     : https://prove2.me/theorems/6ece56ff-3c65-5640-8a48-00de57ba845a
-- title:
--   Algebra Tools: jq Rec
-- statement:
--   The Algebra Tools construction uses the jq Rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwJqRec.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwJqRec.lean#L8-L19

import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_ff.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameParahoricRepSplitsAsProduct
import Definitions.hex_f3.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwJqRec
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.V.AlgebraTools.jqRec :
    ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (a : Weil h →* (w.adicCompletion E)ˣ) (ha : IsLocalArtin h a) (ε : EpsFamily A) (rc : IrrGL (w.adicCompletion E) → WD h), Laws a ha ε rc → ∀ (n : ℕ) (π : IrrRep (GL (Fin n) (w.adicCompletion E))) (ψ : Fin n → (w.adicCompletion E)ˣ →* ℂˣ), (∀ i, IsSmoothChar (ψ i)) → IsSubquotient π.ρ (prinSeries ψ) → ∀ σ : Weil h, (rc (cls π)).charPol σ = ∏ i, (X - C ((ψ i (a σ) : ℂˣ) : ℂ)) := by sorry
