-- Prove2me | Theorems.hex_cc.hex_5d.Thm_DiscreteGroups_sglob_DzType_kappa_ker_A
-- name    : DiscreteGroups.sglob.DzType.kappa_ker_A
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:53:40.984707+00:00
-- url     : https://prove2.me/theorems/cc5df7f8-1b50-5e9c-a4e7-93b4da8b66b6
-- title:
--   Dz Type: kappa ker A
-- statement:
--   The Dz Type construction uses the kappa ker A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalKappa.lean#L65-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalKappa.lean#L65-L71

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_9a.hex_6c.Def_Development_DiscreteGroups_GlobalIrreducibility_DzApprox
import Definitions.hex_9d.hex_15.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsOfMemKOne
import Definitions.hex_4c.hex_df.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsUniformizerValuation
import Definitions.hex_f3.hex_ab.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalKappa
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal ValuativeRel GlobalTheory.SplitWeil
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {Ω : Type} [Field Ω]

theorem DiscreteGroups.sglob.DzType.kappa_ker_A {F : Type} [Field F] [NumberField F] [Algebra F Ω] (A : ValuationSubring Ω)
    (v : HeightOneSpectrum (𝓞 F)) (hv : IsPlaceOver A v) :
    RingHom.ker (kappaQ A : 𝓞 F →+* IsLocalRing.ResidueField A) = v.asIdeal := by sorry
