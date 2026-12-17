-- Prove2me | Theorems.hex_c5.hex_af.Thm_GlobalTheory_PoincChart_exists_sharpOver_cover
-- name    : GlobalTheory.PoincChart.exists_sharpOver_cover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:33:10.579482+00:00
-- url     : https://prove2.me/theorems/c5af3dbc-4258-52ee-b3be-95bb7c58a227
-- title:
--   Poinc Chart: exists sharp Over cover
-- statement:
--   The Poinc Chart construction uses the exists sharp Over cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartSiegelLevelCoverSharpTheta.lean#L78-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartSiegelLevelCoverSharpTheta.lean#L78-L112

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_dd.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelCoverMatrices
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSharpGen
import Definitions.hex_14.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsSharpAndPrim
import Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelShapePrimitivityPullbackDescent
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_8b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsE8IsSharpBasis
import Definitions.hex_ec.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPolAVHypSRetract
import Definitions.hex_6f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelObjectLoweredLevel
import Definitions.hex_2e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothProjectiveStalkFactorial
import Definitions.hex_eb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartFiniteEtaleCoverGenericPointStatement
import Definitions.hex_60.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SharpPolarizationPullbackStableStatement
import Definitions.hex_bf.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartSiegelLevelCoverSharpTheta
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PoincChart
open GlobalTheory.SiegLev GlobalTheory.AbLaw
open MonObj

theorem GlobalTheory.PoincChart.exists_sharpOver_cover (g n k : ℕ) (F : SFam g n (zetaAway n)) (F' : SFam g (n * k) (zetaAway (n * k)))
    (κ : cycAway n →+* cycAway (n * k)) (q : F'.X ⟶ F.X) (hn : 0 < n) (hk3 : 3 ≤ k) (hko : Odd k)
    (hζ : κ (zetaAway n) = zetaAway (n * k) ^ k) (hqs : q ≫ F.s = F'.s ≫ spMap κ)
    (hq : SiegLev.SRel F'.univ F.univ k 1 q) (W : Matrix (Fin 8) (Fin 8) ℤ) (J : Type) [Finite J]
    (a : J → Matrix (Fin 8) (Fin 8) ℤ) (w w' : J)
    (bas : (Fin (2 * (8 * g)) → ℤ) ≃ₗ[ℤ] (Fin 8 → (Fin g ⊕ Fin g → ℤ))) (hW : IsE8 W) (hb : IsSharpBasis W bas)
    (hw : (W + W.transpose) * a w = W) (hw' : (W + W.transpose) * a w' = W.transpose)
    (hs : ∀ u v, ∃ j, a j = Matrix.single u v 1) :
    ∃ (b : TBase (cycAway (n * k)) k) (t : TObj (8 * g) k J b F'.s), t.Prim w w' ∧ SharpOver F W t.pol q := by sorry
