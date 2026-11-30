-- Prove2me | Theorems.hex_b8.hex_d1.Thm_Formalism_MainNotions_BridgeLemma_L2_decay_pointwise_estimate
-- name    : Formalism.MainNotions.BridgeLemma.L2_decay_pointwise_estimate
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:53:16.484925+00:00
-- url     : https://prove2.me/theorems/b8d13da9-6933-5510-a37b-9fb6d886763b
-- title:
--   Bridge Lemma: L2 decay pointwise estimate
-- statement:
--   The Bridge Lemma construction uses the L2 decay pointwise estimate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyStatementOfItemsFourSeven.lean#L1764-L1881
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyStatementOfItemsFourSeven.lean#L1764-L1881

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt MeasureTheory
open scoped ENNReal

theorem Formalism.MainNotions.BridgeLemma.L2_decay_pointwise_estimate (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Cn C1 CPT CDl Cc C : ℝ)
    (hPT : 0 ≤ CPT) (hCc : 0 ≤ Cc) (hC : CPT + Cc + 6 ≤ C)
    (hA1 : VanishingOnXAndXPlusBranching.adm1 D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 CPT)
    (hA2 : VanishingOnXAndXPlusBranching.adm2 D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 CDl)
    (hP1 : VanishingOnXAndXPlusBranching.Conclusion1 D large₂ C' Cl Cg cb Cu cT CT C0 C1 Cc) (hH0 : Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0)
    (τ : D.what₂.Tau) (w w' : D.what₂.Word) (hTT : HypTT D w w') (θ : ℝ) (hθ : normWin D large₂ C1 θ)
    (W : LocW D.R.k D.R.rS) (hGW : GoodW D τ w w' θ W) (S : LocS W) (hGS : GoodS D (lamD D τ) S)
    (hdeg : S.deg = D.dsig τ) (γ : MatKR D.R.k D.R.rS) (p : Point ℂ (D.R.rS + 1)) (hRel : RelPt D W.z W.z' γ p) (θ' : ℝ)
    (hθ' : normWin D large₂ C1 θ') (νR : Measure (Mt D.R.k D.R.rS)) (hν : RMeas D W γ θ' νR)
    (l : ℕ) (hl : l ≤ D.R.rS + 1) (q : ℕ) (hq : (q : ℝ) * l ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3) :
    normalizedLocalScale D w * Gf D.R.k D.R.rS W.z W.z' γ ^ D.R.k * hsNormSq (S.J νR γ) * ‖DminN W.z W.z' γ l‖ ^ (2 * q) ≤
      lossV large₂.sc.b C D.R.m W.z W.z' γ p * (tvPr D τ w' ^ D.R.k)⁻¹ * (Module.finrank ℂ W.Wp : ℝ) *
        (large₂.sc.b ^ (CDl * (D.R.m : ℝ) ^ 2)) ^ (2 * q) := by sorry
