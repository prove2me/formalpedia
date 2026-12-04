-- Prove2me | Theorems.hex_57.hex_57.Thm_GlobalTheory_PlaceInjectivity_eq_or_conj_of_comap_eq
-- name    : GlobalTheory.PlaceInjectivity.eq_or_conj_of_comap_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:36:42.481478+00:00
-- url     : https://prove2.me/theorems/575777c2-e6c8-5096-99c6-efff18a98132
-- title:
--   Place Injectivity: eq or conj of comap eq
-- statement:
--   The Place Injectivity construction uses the eq or conj of comap eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SplitPlacesInjective.lean#L10-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SplitPlacesInjective.lean#L10-L39

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_f1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLiftAt
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlacesInjective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.TypeRec GlobalTheory.TypeVec
attribute [local instance] GlobalTheory.TypeRec.factG Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.PlaceInjectivity

theorem GlobalTheory.PlaceInjectivity.eq_or_conj_of_comap_eq {L : Type} [Field L] [NumberField L] [IsCMField L]
    (P P' : HeightOneSpectrum (𝓞 L))
    (h : P.asIdeal.comap (algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L)) =
      P'.asIdeal.comap (algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L))) :
    P' = P ∨ ∀ x : 𝓞 L, x ∈ P'.asIdeal ↔ IsCMField.ringOfIntegersComplexConj L x ∈ P.asIdeal := by sorry
