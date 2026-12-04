-- Prove2me | Theorems.hex_b2.hex_c9.Thm_P2M_GlobalTheory_HeckeScalarAll_iSup_finset_stable__9244b4744d85
-- name    : P2M_GlobalTheory_HeckeScalarAll_iSup_finset_stable__9244b4744d85
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:20:58.672762+00:00
-- url     : https://prove2.me/theorems/b2c9f556-945d-5924-8d08-0503ebc2960c
-- title:
--   P2 M Global Theory Hecke Scalar All i Sup finset stable  9244b4744d85: P2 M Global Theory Hecke Scalar All i Sup finset stable  9244b4744d85
-- statement:
--   The P2 M Global Theory Hecke Scalar All i Sup finset stable  9244b4744d85 construction uses the P2 M Global Theory Hecke Scalar All i Sup finset stable  9244b4744d85 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SphericalHeckeScalarOnTypeSpacesAllPlaces.lean#L211-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SphericalHeckeScalarOnTypeSpacesAllPlaces.lean#L211-L218

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_31.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RowsExhaust
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitExEveryDatum
import Definitions.hex_ce.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevelStatement
import Definitions.hex_0e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSphericalStatement
import Definitions.hex_b0.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SphericalHeckeScalarOnTypeSpacesAllPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
open GlobalTheory GlobalTheory.HeckeScalarAll
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]

theorem P2M_GlobalTheory_HeckeScalarAll_iSup_finset_stable__9244b4744d85 (t : Finset (Submodule ℂ (GAf L n → W)))
    (ht : ∀ i ∈ t, ∀ h, ∀ f ∈ i, NG.rt L n h f ∈ i) (h : GAf L n) :
    ∀ f ∈ (⨆ i ∈ t, i), NG.rt L n h f ∈ (⨆ i ∈ t, i) := by sorry

alias «GlobalTheory».«HeckeScalarAll».«iSup_finset_stable'» := P2M_GlobalTheory_HeckeScalarAll_iSup_finset_stable__9244b4744d85
