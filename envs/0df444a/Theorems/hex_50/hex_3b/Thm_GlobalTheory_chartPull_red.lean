-- Prove2me | Theorems.hex_50.hex_3b.Thm_GlobalTheory_chartPull_red
-- name    : GlobalTheory.chartPull_red
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T03:19:00.664263+00:00
-- url     : https://prove2.me/theorems/503b3fc5-3606-56aa-8f31-24f79ac52f3a
-- title:
--   Global Theory: chart Pull red
-- statement:
--   The Global Theory construction uses the chart Pull red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConnectedDieudonneFunctorQuasiLogarithms.lean#L179-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConnectedDieudonneFunctorQuasiLogarithms.lean#L179-L209

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_c0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstLiftXPowFrob
import Definitions.hex_3e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConnectedPDivGroupChartOfIsConnStatement
import Definitions.hex_89.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedPDivGroupFormalLawCoordinatesStatement
import Definitions.hex_be.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCommFormalGroupLawOfIsLawOfStatement
import Definitions.hex_b9.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMapOfAddFormalGroupLawEvalPointsStatement
import Definitions.hex_0c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigidifiedExtensionOfSeriesPairStatement
import Definitions.hex_05.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionPresentationOfSeriesPairsStatement
import Definitions.hex_23.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfFormalGroupLawCoboundaryOneEqZeroStatement
import Definitions.hex_38.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesEvalAtNilpotentXEqCoordinate
import Definitions.hex_31.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogReducesStatement
import Definitions.hex_97.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmPullbackTeichmullerLift
import Definitions.hex_16.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffSubstZero
import Definitions.hex_71.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapExists
import Definitions.hex_1b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionMap
import Definitions.hex_db.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittModuleFreeFiniteOfReduction
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffSubstOfZero
import Definitions.hex_76.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModNoPTorsion
import Definitions.hex_c6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRigidExtensionsEqHeightAndDimAddDual
import Definitions.hex_40.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCommFormalGroupLawMapStatement
import Definitions.hex_1d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePowerSeriesSemilinearPDivGroupHomChaStatement
import Definitions.hex_fb.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearPDivGroupHomChartConstantCoeffSubstStatement
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedPDivGroupChartSemilinearHomIsFormalGrouStatement
import Definitions.hex_e9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionPresentationNaturalSemilinearStatement
import Definitions.hex_2a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapFormalGroupLawQuasiLogarithmsStatement
import Definitions.hex_80.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConnectedDieudonneFunctorQuasiLogarithms
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open GlobalTheory
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.chartPull_red {k k' : Type} [Field k] [CharP k p] [PerfectRing k p] [Field k'] [CharP k' p]
    [PerfectRing k' p] {σ : k →+* k'} {G : PDivGroup p k} {G' : PDivGroup p k'} {d e : ℕ}
    (c : Chart G d) (c' : Chart G' e) {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k}
    {ν : Fin e → MvPowerSeries (Fin e ⊕ Fin e) k'} (hμ : IsLaw μ) (hν : IsLaw ν) (hc : c.IsLawOf μ)
    (hc' : c'.IsLawOf ν) (s : SemiHom σ G' G) (m : Mod p hμ → Mod p hν) (hm : IsChartPull c c' hμ hν s m)
    (ρ : MvPowerSeries (Fin d ⊕ Fin d) k × (Fin d → k) →ₗ[k] G.RigExt)
    (ρ' : MvPowerSeries (Fin e ⊕ Fin e) k' × (Fin e → k') →ₗ[k'] G'.RigExt)
    (hρ : ∀ t w (z : G.cocycles) (u : G.omega), (∀ n, z.1 n = c.ev₂ n t) →
      (∀ n, u.1 n = ∑ i, w i • dUnit k (c.x n i)) → ρ (t, w) = G.rigMk (z, u))
    (hρ' : ∀ t w (z : G'.cocycles) (u : G'.omega), (∀ n, z.1 n = c'.ev₂ n t) →
      (∀ n, u.1 n = ∑ i, w i • dUnit k' (c'.x n i)) → ρ' (t, w) = G'.rigMk (z, u))
    (r : Mod p hμ →ₛₗ[(WittVector.constantCoeff : WittVector p k →+* k)] G.RigExt)
    (r' : Mod p hν →ₛₗ[(WittVector.constantCoeff : WittVector p k' →+* k')] G'.RigExt)
    (hr : ∀ (f : quasiLog p hμ) t w, Red p (cob1 (fun i => Katz.lift p (μ i)) f.1) t → RedV p (lin f.1) w →
      r (Submodule.Quotient.mk f) = ρ (t, w))
    (hr' : ∀ (f : quasiLog p hν) t w, Red p (cob1 (fun i => Katz.lift p (ν i)) f.1) t → RedV p (lin f.1) w →
      r' (Submodule.Quotient.mk f) = ρ' (t, w)) (x : Mod p hμ) :
    r' (m x) = s.rig (r x) := by sorry
