-- Prove2me | Theorems.hex_84.hex_f7.Thm_GlobalTheory_Hk3_OpsRows_exists_ops
-- name    : GlobalTheory.Hk3.OpsRows.exists_ops
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T21:07:36.978919+00:00
-- url     : https://prove2.me/theorems/84f75ef3-809f-5d80-81ae-0e7aff68c1f3
-- title:
--   Ops Rows: exists ops
-- statement:
--   The Ops Rows construction uses the exists ops property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsSphericalOperatorsRowsNormalEigenspaces.lean#L119-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsSphericalOperatorsRowsNormalEigenspaces.lean#L119-L223

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalFamilyOrthogonalDecomposition
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_3f.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesPropertiesStatement
import Definitions.hex_2a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelOperatorsAtPrimeOffLevelDatumStatement
import Definitions.hex_39.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalHeckeCombinationsCommuteFixedVectorsStatement
import Definitions.hex_3e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalHeckeConjPlaceEqDualLabelStatement
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVectorStatement
import Definitions.hex_9e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeterssonAdjointHeckeOperatorEqDualLabelStatement
import Definitions.hex_80.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSphericalOperatorsRowsNormalEigenspaces
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.OpsRows
variable {D : D7}
variable {V : HSp D} {S : D.what₂.Tau → SPar} {θ : InfFam D} {M : DSModel V S}

theorem GlobalTheory.Hk3.OpsRows.exists_ops (J : Subgroup (GA D V)) (χ : GA D V → ℂ) (SF : Finset (HeightOneSpectrum (𝓞 D.host.F)))
    (μ : Measure (GA D V)) (𝓕 : Set (GA D V)) (hθ : IsInfFam θ) (hμ : μ.IsHaarMeasure) (h𝓕 : IsFundamentalDomain (GQ V) 𝓕 μ)
    (hS : SchurMult θ M (J : Set (GA D V)) χ μ 𝓕) (H : HMod (MMap M)) (W : Submodule ℂ (MMap M)) (hH : H.Is W (ipM M μ 𝓕))
    (hW : W ≤ Mult θ M (J : Set (GA D V)) χ) (ok : Pl D.host.E → Prop)
    (hfull : ∀ P d B, Hecke₂ V (J : Set (GA D V)) χ SF P d B ↔ ok P ∧ SphOp V P d B)
    (hhyp : ∀ P, ok P → ∀ k ∈ hyp V P, k ∈ J ∧ χ k = 1)
    (hkeep : ∀ P, ok P → ∀ c, ∀ U ∈ W, postOn M (hk V P c) U ∈ W) :
    ∃ h : Pl D.host.E → (List ℤ →₀ ℂ) → Module.End ℂ H.H,
      (∀ P, ok P → ∀ c x, H.e (h P c x) = postOn M (hk V P c) (H.e x)) ∧ NormalFam ok h ∧
      (⨆ a, (partFull θ M (J : Set (GA D V)) χ SF a).comap H.e) = ⊤ ∧
      (∀ a P, ok P → ∀ cc, ∀ x ∈ (partFull θ M (J : Set (GA D V)) χ SF a).comap H.e, h P cc x = evC V P (a P) cc • x) ∧
      ∀ (a : Pl D.host.E → List ℤ → ℂ) x, (∀ P d, ok P → IsLab V P d → h P (Finsupp.single d 1) x = a P d • x) →
        x ∈ (partFull θ M (J : Set (GA D V)) χ SF a).comap H.e := by sorry
