-- Prove2me | Theorems.hex_b7.hex_c3.Thm_GlobalTheory_WildSetSQ_chi_wild_over_g
-- name    : GlobalTheory.WildSetSQ.chi_wild_over_g
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:47:53.984453+00:00
-- url     : https://prove2.me/theorems/b7c3b9de-c46d-5930-b40e-8517b5d58aa2
-- title:
--   Wild Set SQ: chi wild over g
-- statement:
--   The Wild Set SQ construction uses the chi wild over g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalGlobalCompatibilityAtTypes.lean#L51-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalGlobalCompatibilityAtTypes.lean#L51-L71

import Mathlib
import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_bb.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_GaloisConditionFiveExtraOf
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_90.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowSubOneEq
import Definitions.hex_e9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen
import Definitions.hex_fb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalCompatibilityAtTypes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory GlobalTheory.WildSetSQ

theorem GlobalTheory.WildSetSQ.chi_wild_over_g (D : D7) (i : D.nd.Loc) (v : HeightOneSpectrum (𝓞 D.host.E)) (hS : v ∈ D.nd.S i)
    (k : Fin 2) (hk : v ∈ placesOver D.host.E (D.host.g k)) (σ : GE D.nd)
    (hσ : σ ∈ wildSet D.nd (D.nd.plOm.1 v)) : D.nd.chi i 1 σ = 1 := by sorry
