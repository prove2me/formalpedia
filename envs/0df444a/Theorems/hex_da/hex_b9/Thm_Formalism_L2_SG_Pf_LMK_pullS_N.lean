-- Prove2me | Theorems.hex_da.hex_b9.Thm_Formalism_L2_SG_Pf_LMK_pullS_N
-- name    : Formalism.L2.SG.Pf.LMK.pullS_N
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:28:58.91743+00:00
-- url     : https://prove2.me/theorems/dab9bbda-be9d-506b-90ae-bd224a2c1399
-- title:
--   LMK: pull S N
-- statement:
--   The LMK construction uses the pull S N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModelKS.lean#L623-L654
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocModelKS.lean#L623-L654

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

theorem Formalism.L2.SG.Pf.LMK.pullS_N {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
    (hA : ∀ p, Agree δ M p) (T T' : ℕ) (p : PlF D) {m s : ℕ} (hs : 1 ≤ s) (hm : m + s ≤ D.R.rS + 1)
    (hnt : ¬ (m + s = D.R.rS + 1 ∧ s = 1)) {h h' : TB.Pt D.host.E} {w w' : Point D.host.E m}
    (hw : ptOfList m h = some w) (hw' : ptOfList m h' = some w') {W W' : Point D.host.E (m + s)}
    {t t' : D.host.E} (ht : t ≠ 0) (ht' : t' ≠ 0)
    (hW : W.1 = w.1 ++ [(sgn D (m + s) * t, s)]) (hW' : W'.1 = w'.1 ++ [(sgn D (m + s) * t', s)]) :
    (pullS M δ T T' (m + s) s p).N t t' h h' =
      (A5.modK (M p).R (uS δ p (m + s) s * (D.s.atP p).ιE t) *
        A5.modK (M p).R (uS δ p (m + s) s * (D.s.atP p).ιE t')) ^ (s * (s - 1) / 2) *
      (dph M δ T T' (m + s) s p t * (starRingEnd ℂ) (dph M δ T T' (m + s) s p t') *
        locK M δ T T' p (m + s) W W') := by sorry
