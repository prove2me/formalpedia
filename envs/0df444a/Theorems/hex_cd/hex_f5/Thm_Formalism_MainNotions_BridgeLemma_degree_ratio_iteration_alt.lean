-- Prove2me | Theorems.hex_cd.hex_f5.Thm_Formalism_MainNotions_BridgeLemma_degree_ratio_iteration_alt
-- name    : Formalism.MainNotions.BridgeLemma.degree_ratio_iteration_alt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:54:21.459267+00:00
-- url     : https://prove2.me/theorems/cdf5e852-2926-5b65-994d-b011bba42826
-- title:
--   Bridge Lemma: degree ratio iteration alt
-- statement:
--   The Bridge Lemma construction uses the degree ratio iteration alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyStatementOfItemsFourSeven.lean#L2197-L2258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyStatementOfItemsFourSeven.lean#L2197-L2258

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

theorem Formalism.MainNotions.BridgeLemma.degree_ratio_iteration_alt (D : D7) (large₂ : SizeData₂ D) {C' Cl Cg cb Cu cT CT C0 Cn C1 CDl : ℝ}
    (hA2 : VanishingOnXAndXPlusBranching.adm2 D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 CDl) (hH0 : Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0)
    (τ : D.what₂.Tau) (w w' : D.what₂.Word) (hTT : HypTT D w w') (θ : ℝ) (hθ : normWin D large₂ C1 θ)
    (W : LocW D.R.k D.R.rS) (hGW : GoodW D τ w w' θ W) (l : ℕ) (hl : l ≤ D.R.rS + 1)
    (μsec : ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ) (hμ : IsSection D.R.k D.R.rS W.z W.z' μsec)
    (γ : MatKR D.R.k D.R.rS) (p : Point ℂ (D.R.rS + 1)) (hRel : RelPt D W.z W.z' γ p) (θ' : ℝ)
    (hθ' : normWin D large₂ C1 θ') (νR : Measure (Mt D.R.k D.R.rS)) (hν : RMeas D W γ θ' νR)
    (cf : LocS W → ℝ) (E M : ℝ) (hE : 0 ≤ E) (hM : 0 ≤ M) (hcf : ∀ A, 0 ≤ cf A)
    (hK : ∀ (lam'' : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (A : LocS W),
      l1dist lam'' (lamD D τ) ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3 → GoodS D lam'' A →
      ‖jhUnit D w w' A μsec νR γ‖ ≤ cf A * M)
    (hstep : ∀ (lam'' : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (A : LocS W),
      l1dist lam'' (lamD D τ) ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3 → GoodS D lam'' A →
      ∀ (I : Finset (Fin (2 * D.R.rS + D.R.k + 1))) (s : ℝ), I.card = l → (s = 1 ∨ s = -1) →
        ∀ A' : LocS W, GoodS D (lam'' + s • epsI I) A' → cf A' ≤ E * cf A) :
    ∀ (j : ℕ) (lam' : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (A₀ : LocS W), GoodS D lam' A₀ →
      l1dist lam' (lamD D τ) + (j : ℝ) * l ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3 →
      ‖DminN W.z W.z' γ l‖ ^ j * ‖jhUnit D w w' A₀ μsec νR γ‖ ≤
        (large₂.sc.b ^ (CDl * (D.R.m : ℝ) ^ 2) * E) ^ j * (cf A₀ * M) := by sorry
