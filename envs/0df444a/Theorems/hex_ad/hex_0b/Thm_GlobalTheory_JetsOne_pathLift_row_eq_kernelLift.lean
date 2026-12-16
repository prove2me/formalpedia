-- Prove2me | Theorems.hex_ad.hex_0b.Thm_GlobalTheory_JetsOne_pathLift_row_eq_kernelLift
-- name    : GlobalTheory.JetsOne.pathLift_row_eq_kernelLift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:35:36.102813+00:00
-- url     : https://prove2.me/theorems/ad0b1ad2-1621-582a-be02-f485fa60a625
-- title:
--   Jets One: path Lift row eq kernel Lift
-- statement:
--   The Jets One construction uses the path Lift row eq kernel Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/JetsGrid.lean#L116-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/JetsGrid.lean#L116-L126

import Mathlib
import Definitions.hex_d3.hex_72.Def_Development_AutomorphicArithmetic_LocalEmbeddings_JetsGlue
import Definitions.hex_db.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DenseOfPolynomialStdGaussianMemSchwartzStatement
import Definitions.hex_48.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastColumnArrowRealAverageFunctionalStatement
import Definitions.hex_5f.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealActionOnVertexWeightContinuousStatement
import Definitions.hex_2c.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaFunOFockMovedVecTop
import Definitions.hex_50.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelGridRationalLeftInvariant
import Definitions.hex_a2.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KerFockMovedReal
import Definitions.hex_29.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMeasDefOfIsTermVol
import Definitions.hex_59.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacEqJets
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_8d.hex_97.Def_Development_AutomorphicArithmetic_LocalEmbeddings_JetsGrid
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4e.hex_d4.Thm_Formalism_L2_Th1_H_IsQuadFn_right
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.DefStep
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsOpenCompactLevel IsDefiniteSpace)
open scoped ComplexOrder Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.JetsOne
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}

theorem GlobalTheory.JetsOne.pathLift_row_eq_kernelLift (M : Vol G) (ker : ∀ i, GA D (G.V (.grid i D.R.m)) → GA D (G.V (.grid (i + 1) D.R.m)) → ℂ)
    (φ : Fn G (.grid 0 D.R.m)) :
    ∀ (n : ℕ) (f : ∀ i : Fin n, Sch G (.right i D.R.m)), (∀ i : Fin n, ∀ g h, ker i g h = W.ker (.chi i D.R.m) (f i) g h) →
      liftP W M (rowPath T D.R.m n) (rowFam D.R.m n f) φ =
        liftC (V := fun i => G.V (.grid i D.R.m)) (fun i => M.ν (.grid i D.R.m)) (fun i => M.fd (.grid i D.R.m)) ker φ n
  := by sorry
