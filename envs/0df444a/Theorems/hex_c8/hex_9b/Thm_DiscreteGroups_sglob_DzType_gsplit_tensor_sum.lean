-- Prove2me | Theorems.hex_c8.hex_9b.Thm_DiscreteGroups_sglob_DzType_gsplit_tensor_sum
-- name    : DiscreteGroups.sglob.DzType.gsplit_tensor_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:47:18.483126+00:00
-- url     : https://prove2.me/theorems/c89b1880-e238-518a-9351-bcc8150d5000
-- title:
--   Dz Type: gsplit tensor sum
-- statement:
--   The Dz Type construction uses the gsplit tensor sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalSplit.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalSplit.lean#L16-L28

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
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem DiscreteGroups.sglob.DzType.gsplit_tensor_sum {V V' V'' : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V'] [AddCommGroup V''] [Module ℂ V'']
    [FiniteDimensional ℂ V''] (a : WDRep h V) (b : WDRep h V') (c : WDRep h V'') :
    (a.tensor (b.sum c)).Iso ((a.tensor b).sum (a.tensor c)) := by sorry
