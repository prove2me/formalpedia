-- Prove2me | Theorems.hex_5d.hex_72.Thm_GlobalTheory_ArcGamma_exists_keyIntegral
-- name    : GlobalTheory.ArcGamma.exists_keyIntegral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:53:49.500425+00:00
-- url     : https://prove2.me/theorems/5d72f43a-79d4-5953-bdbc-30bc54c93756
-- title:
--   Arc Gamma: exists key Integral
-- statement:
--   The Arc Gamma construction uses the exists key Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsKeyIntegral.lean#L97-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsKeyIntegral.lean#L97-L151

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_6c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_DegenerationDataBaseChangesExistPid
import Definitions.hex_81.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ValuationEqOfIsLocGen
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsFibreOfIffIsPolFibre
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ValueAtNormalForm
import Definitions.hex_d4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsKeyIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcGamma

theorem GlobalTheory.ArcGamma.exists_keyIntegral {K : Type} [Field K] [NumberField K] {w : HeightOneSpectrum (𝓞 K)} {V Fr : Type} [CommRing V]
    [IsDomain V] [Field Fr] [Algebra V Fr] (hi : Function.Injective (algebraMap V Fr)) {io : K →+* Fr}
    (hval : ∀ y : K, io y ∈ Set.range (algebraMap V Fr) ↔ w.valuation K y ≤ 1)
    {D : Out.DegPre K} {DV : Out.DegPre V} {DF : Out.DegPre Fr} (pw : Out.IsPullDeg (algebraMap V Fr) DV DF)
    (pK : Out.IsPullDeg io D DF) {th : D.P.L.Sec} {thw : DV.P.L.Sec} {th₁ th₂ : DF.P.L.Sec} {gm : Fr} (hgm : gm ≠ 0)
    (nw : ThNZ thw) (h₁ : ThBC pw thw th₁) (h₂ : ThBC pK th th₂) (hm : ThMul gm th₁ th₂) {g₀ n₀ v hv}
    {B : Out.PolAV (Sp (𝓞 K))} {φ : D.P.A.left ⟶ B.A.left}
    (hφ : IsGrpPullback D.P.A B.A (spMap (algebraMap (𝓞 K) K)) φ) {ρ : 𝓞 K →+* V} {ψ : DV.P.A.left ⟶ B.A.left}
    (hρ : ∀ x, algebraMap V Fr (ρ x) = io (x : K)) (hψ : IsGrpPullback DV.P.A B.A (spMap ρ) ψ)
    (hc : prj pw ≫ ψ = prj pK ≫ φ) {M : Matrix (Fin D.P.g) (Fin D.P.g) K}
    (hM : IsModelAt B ⟨D.P, g₀, D.rig, D.rig_gen, th, n₀, v, hv⟩ φ w M) :
    ∃ x' : KeyIn Fr, KeyPB x' ⟨D.P, g₀, D.rig, D.rig_gen, th, n₀, v, hv⟩ io ∧ KeyIntegral V x' gm⁻¹ (io M.det) := by sorry
