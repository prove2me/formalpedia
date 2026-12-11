-- Prove2me | Theorems.hex_8c.hex_08.Thm_GlobalTheory_LevelSeries_ArchAct_det_pow_mem
-- name    : GlobalTheory.LevelSeries.ArchAct.det_pow_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-11T06:50:51.360666+00:00
-- url     : https://prove2.me/theorems/8c08b04b-e44f-5830-8521-b2aa84c27669
-- title:
--   Arch Act: det pow mem
-- statement:
--   The Arch Act construction uses the det pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RealRationalPointActsHarmonicSubstitution.lean#L28-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RealRationalPointActsHarmonicSubstitution.lean#L28-L48

import Mathlib
import Definitions.hex_2a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValRingLocRing
import Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_be.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNatCastSmulCoeffIsIntegral
import Definitions.hex_9f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHomogeneousOfRowDeg
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilRepRealPointFockVectorSubstitutionStatement
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealPointActsOnThetaFockVacuaByDetPowerStatement
import Definitions.hex_44.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealComponentEqConjInverseRationalMatrixStatement
import Definitions.hex_fb.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockSubstitutionPreservesHarmonicLetterPolynomiaStatement
import Definitions.hex_80.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockSubstitutionHomogeneousCoeffMemAfterScalingStatement
import Definitions.hex_03.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanFiniteTranslatesVacuumThetaFockVacuaStatement
import Definitions.hex_40.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealRationalPointActsHarmonicSubstitution
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
noncomputable section
open GlobalTheory GlobalTheory.LevelSeries GlobalTheory.LevelSeries.ArchAct

theorem GlobalTheory.LevelSeries.ArchAct.det_pow_mem {n : ℕ} (O : Subring ℂ) (z : ℂ) (g : GL (Fin n) ℂ)
    (h1 : ∀ x y, z * (g : Matrix (Fin n) (Fin n) ℂ) x y ∈ O)
    (h2 : ∀ x y, z * ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) x y ∈ O) (k : ℤ) :
    z ^ (n * k.natAbs) * (g : Matrix (Fin n) (Fin n) ℂ).det ^ k ∈ O := by sorry
