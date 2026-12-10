-- Prove2me | Theorems.hex_5b.hex_8f.Thm_PositivityTheory_Rg_Sw_Glob_WEq_cc_isIntegral
-- name    : PositivityTheory.Rg.Sw.Glob.WEq.cc_isIntegral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T20:45:00.25641+00:00
-- url     : https://prove2.me/theorems/5b8f7d2c-f240-5cb8-b531-2ee9933b8fd3
-- title:
--   WEq: cc is Integral
-- statement:
--   The WEq construction uses the cc is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/WittEqA.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/WittEqA.lean#L43-L44

import Definitions.hex_07.hex_16.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_SigOKOf
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_45.hex_86.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__AlgebraMapNormOfBasisOneSqrt_07cf76d090f2548e
import Definitions.hex_7f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsCongrIffTraceFormsIsometricCm
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_54.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLagrangianDecompositionInert
import Definitions.hex_cc.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeOfLevelClass
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_WittEqA
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexConjugate nonZeroDivisors
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.WEq
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
local notation "hermF" => ReciprocityTheory.ChartRestriction.G.FD.herm
local notation "ccF" => ReciprocityTheory.ChartRestriction.G.FD.cc

theorem PositivityTheory.Rg.Sw.Glob.WEq.cc_isIntegral {z : E} (h : IsIntegral ℤ z) : IsIntegral ℤ (cc z) := by sorry
