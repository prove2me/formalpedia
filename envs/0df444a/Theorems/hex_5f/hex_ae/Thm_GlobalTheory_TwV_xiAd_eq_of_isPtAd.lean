-- Prove2me | Theorems.hex_5f.hex_ae.Thm_GlobalTheory_TwV_xiAd_eq_of_isPtAd
-- name    : GlobalTheory.TwV.xiAd_eq_of_isPtAd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T02:11:33.411397+00:00
-- url     : https://prove2.me/theorems/5fae08be-6099-5aad-a3ec-c289abf67dec
-- title:
--   Tw V: xi Ad eq of is Pt Ad
-- statement:
--   The Tw V construction uses the xi Ad eq of is Pt Ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicChainDatumCharacterLawsJointKernel.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicChainDatumCharacterLawsJointKernel.lean#L33-L42

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_ce.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointsExistAndClassPointsRepresentativesStatement
import Definitions.hex_2a.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CouplingCosetEqChartPointCosetStatement
import Definitions.hex_67.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepCharacterLawsNormOneIdelesOfKernelChainStatement
import Definitions.hex_30.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAdelicDatumRationalInvarianceOfKernelChainStatement
import Definitions.hex_38.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicDatumInvarianceSupportKernelChainStatement
import Definitions.hex_b4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicFiniteDatumIntegralOffBadPrimesStatement
import Definitions.hex_a1.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumDependsOnlyAtBadPlacesMatrixStepStatement
import Definitions.hex_29.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumLevelEquivarianceAtMatrixStepsStatement
import Definitions.hex_76.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumDependsOnlyAtBadPlacesFirstCoupledSteStatement
import Definitions.hex_1d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicDatumLevelEquivarianceFirstCoupledStepStatement
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SymmTransSymm
import Definitions.hex_61.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepAdelicDatumLevelEquivarianceStatement
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_ff.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicChainDatumCharacterLawsJointKernel
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_59.hex_7a.Thm_Formalism_L2_Th1_B_E2_cX
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {Kc : G.Consts} {Y : DivX D} {cX : ExtraC}
  {ex : Extra D L hT Gi Gl Kc Y cX} {t : KerEntTied ex} {u : D.what₂.Word} {μ : D.what₂.Tup} {St : ChainCharts D u μ}
  {A : AdData t u μ St} {a : 𝓞 D.host.E}

theorem GlobalTheory.TwV.xiAd_eq_of_isPtAd (hW : ∀ i hi, PtAway A a i hi) {i : ℕ} {hi : i + 1 ≤ D.R.m}
    {β : (St i (Nat.le_of_succ_le hi)).Ch} {β' : (St (i + 1) hi).Ch} {x : UA D i (Nat.le_of_succ_le hi)} {x' : UA D (i + 1) hi}
    {p : ChPt (R := D.R) t.sel (t.tup μ) (t.word u) i} {p' : ChPt (R := D.R) t.sel (t.tup μ) (t.word u) (i + 1)}
    (hp : IsPtAd A a i (Nat.le_of_succ_le hi) β x p) (hp' : IsPtAd A a (i + 1) hi β' x' p') (z : HomE D.host.E (D.R.N i) (D.R.N (i + 1))) :
    xiAd A a i hi β β' x x' z = t.seam.σ₀ (xiPt A i hi β β' p p' (seamHom t.seam (inFr
      (toStdCo (D.sp.cm.sig : D.host.E →+* D.host.E) (gramN D i (Nat.le_of_succ_le hi)) (A.crd i (Nat.le_of_succ_le hi)))
      (toStdCo (D.sp.cm.sig : D.host.E →+* D.host.E) (gramN D (i + 1) hi) (A.crd (i + 1) hi)) z))) := by sorry
