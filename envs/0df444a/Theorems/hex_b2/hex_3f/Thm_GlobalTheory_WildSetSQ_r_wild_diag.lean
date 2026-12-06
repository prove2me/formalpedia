-- Prove2me | Theorems.hex_b2.hex_3f.Thm_GlobalTheory_WildSetSQ_r_wild_diag
-- name    : GlobalTheory.WildSetSQ.r_wild_diag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:29.084578+00:00
-- url     : https://prove2.me/theorems/b23f0e9a-8b08-5099-820a-787d8ef9bbb0
-- title:
--   Wild Set SQ: r wild diag
-- statement:
--   The Wild Set SQ construction uses the r wild diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalGlobalCompatibilityAtTypes.lean#L73-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalGlobalCompatibilityAtTypes.lean#L73-L105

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

theorem GlobalTheory.WildSetSQ.r_wild_diag (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
    (h32 : SumRepresentations.ConclusionG5 D) (hHG : HG D.nd D.naut i) (hr : GoodR D.nd i r) (v : HeightOneSpectrum (𝓞 D.host.E))
    (hv : v ∈ D.nd.S i ∨ v ∈ D.nd.Q i)
    (hcase : v ∈ D.nd.Q i ∨ v ∈ placesOver D.host.E D.host.pde ∨
      (D.nd.l i = D.host.pde ∧ v ∈ placesOver D.host.E D.host.pde'))
    (σ : GE D.nd) (hσ : σ ∈ wildSet D.nd (D.nd.plOm.1 v)) (hχ : D.nd.chi i 1 σ = 1) (x : D.nd.X i) :
    r x σ = 1 := by sorry
