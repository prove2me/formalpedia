-- Prove2me | Theorems.hex_58.hex_f4.Thm_Formalism_L2_SG_Pf_LMK_locK_join
-- name    : Formalism.L2.SG.Pf.LMK.locK_join
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:28:09.724059+00:00
-- url     : https://prove2.me/theorems/58f4f21c-8031-57a0-aff9-e652efed146e
-- title:
--   LMK: loc K join
-- statement:
--   The LMK construction uses the loc K join property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModelKS.lean#L263-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModelKS.lean#L263-L288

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

theorem Formalism.L2.SG.Pf.LMK.locK_join {δ : ∀ p : PlF D, (D.s.atP p).Fp} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
    (hA : ∀ p, Agree δ M p) (T T' : ℕ) (p : PlF D) {m s : ℕ} (hs : 1 ≤ s)
    (hnt : ¬ (m + s = D.R.rS + 1 ∧ s = 1)) {w w' : Point D.host.E m} {W W' : Point D.host.E (m + s)}
    {t t' : D.host.E} (ht : t ≠ 0) (ht' : t' ≠ 0)
    (hW : W.1 = w.1 ++ [(sgn D (m + s) * t, s)]) (hW' : W'.1 = w'.1 ++ [(sgn D (m + s) * t', s)])
    {a a' : Loc.Pt (D.s.atP p).Ep m} (ha : modPt δ T T' p w = some a) (ha' : modPt δ T T' p w' = some a') :
    locK M δ T T' p (m + s) W W' =
      A5.Kp (M p).R (M p).psiR (A5.addBlock (Formalism.MainNotions.LocalModelPeriodLattices.tr a) s (uT δ p (hA p).2.1 (m + s) s t ht))
        (A5.addBlock (Formalism.MainNotions.LocalModelPeriodLattices.tr a') s (uT δ p (hA p).2.1 (m + s) s t' ht')) := by sorry
