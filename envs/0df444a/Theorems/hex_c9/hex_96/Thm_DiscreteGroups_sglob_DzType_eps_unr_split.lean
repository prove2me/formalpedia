-- Prove2me | Theorems.hex_c9.hex_96.Thm_DiscreteGroups_sglob_DzType_eps_unr_split
-- name    : DiscreteGroups.sglob.DzType.eps_unr_split
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:24:58.309752+00:00
-- url     : https://prove2.me/theorems/c996b36f-51fd-5b6e-a902-9fddb72b0b07
-- title:
--   Dz Type: eps unr split
-- statement:
--   The Dz Type construction uses the eps unr split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalSplit.lean#L97-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalSplit.lean#L97-L107

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_9b.hex_f3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands TensorProduct Module
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType

theorem DiscreteGroups.sglob.DzType.eps_unr_split {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} (h : IsPlaceOver A w) (u : WD h) (hu : u.unr) :
    ∃ c : Fin u.lpDim → ℂˣ, ∀ ε : EpsFamily A, IsDeligneEps ε →
      ∀ ψ : AddChar (w.adicCompletion E) Circle, Continuous ψ → ψ ≠ 1 →
      ∀ x : WD h, ε E w h ψ (x.lpChar u) =
        ∏ j, ε E w h ψ (x.lpTwist (unrChar h (c j)) (isSmooth_unrChar h (c j))) := by sorry
