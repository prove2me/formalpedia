-- Prove2me | Theorems.hex_63.hex_d2.Thm_Formalism_L2_SG_Pf_LMK_top_same
-- name    : Formalism.L2.SG.Pf.LMK.top_same
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T07:27:53.483521+00:00
-- url     : https://prove2.me/theorems/63d29c1e-ef07-503f-9c03-224f9a4293f6
-- title:
--   LMK: top same
-- statement:
--   The LMK construction uses the top same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModelKS.lean#L1353-L1366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModelKS.lean#L1353-L1366

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_0b.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_DeterminantFormIdentity
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_5e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralReduction
import Definitions.hex_9d.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelNonzeroModulusDeterminantEq
import Definitions.hex_06.hex_e5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ProdFormulaE
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Definitions.hex_41.hex_c4.Def_Development_AutomorphicArithmetic_BlochKatoExtensions_FundamentalExactSequenceContinuityAllTheories
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Definitions.hex_cc.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKS
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LMK
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.L2.SG.Pf.LMK.top_same {E K α : Type} [Field E] [CommRing K] (R : Subring K) (ψ : AddChar K ℂ) (σ : E →+* K) (u : Kˣ)
    (τ₀ : K) (η : α → A5.Point K) (m : ℕ) (hη : ∀ h, (η h).1.sum = m) (Θ : K → A5.Point K → A5.Point K → ℂ)
    (hper : ∀ x, ∀ r ∈ R, Θ (x + r) = Θ x)
    (hag : ∀ (c : Kˣ) (h h' : A5.Point K), h.1.sum = m → h'.1.sum = m → Θ (c : K) h h' = A5.Ns R ψ 1 h h' c c)
    (hex : ∀ t : E, t ≠ 0 → ∃ n : Fin 3, IsUnit ((u : K) * σ t - τ₀ + (((n : Fin 3) : ℕ) : K)))
    (t t' : E) (ht : t ≠ 0) (h h' : α) :
    (J.topSys R ψ σ u τ₀ η (thetaT R ψ)).N t t' h h' = (J.topSys R ψ σ u τ₀ η Θ).N t t' h h' := by sorry
