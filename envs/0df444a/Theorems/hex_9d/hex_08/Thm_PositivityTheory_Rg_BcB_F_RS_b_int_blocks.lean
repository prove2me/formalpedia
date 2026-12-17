-- Prove2me | Theorems.hex_9d.hex_08.Thm_PositivityTheory_Rg_BcB_F_RS_b_int_blocks
-- name    : PositivityTheory.Rg.BcB.F.RS.b_int_blocks
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:18:40.245779+00:00
-- url     : https://prove2.me/theorems/9d08596b-5bbb-5b59-a235-bd44e4fd9bdf
-- title:
--   RS: b int blocks
-- statement:
--   The RS construction uses the b int blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LocalSeparation/PCtSatB.lean#L73-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LocalSeparation/PCtSatB.lean#L73-L90

import Definitions.hex_de.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_PCtSatDefs
import Definitions.hex_86.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetCoverMatrixValuationOne
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_86.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockLevelsEqIntegralGLOfUnramified
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_32.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevOpParabEqLevOpCt
import Definitions.hex_e1.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockLevelsTwistedConstantTermSplitPlace
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotients
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumSatEqOfIsCT
import Definitions.hex_bc.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_PCtSatB
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host
open PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem PositivityTheory.Rg.BcB.F.RS.b_int_blocks {n a b : ℕ} (h : a + b = n) (w : Pl E) {ϖ : w.adicCompletion E} (h0 : ϖ ≠ 0)
    (m : GLw a w × GLw b w) (X : Matrix (Fin a) (Fin b) (w.adicCompletion E))
    (h1 : GlobalTheory.WeylGL.IntM (blk h w m X)) (h2 : GlobalTheory.WeylGL.IntM ((GlobalTheory.WeylGL.tor h0 fun _ => 1) * (blk h w m X)⁻¹)) :
    (GlobalTheory.WeylGL.IntM m.1 ∧ GlobalTheory.WeylGL.IntM ((GlobalTheory.WeylGL.tor h0 fun _ => 1) * m.1⁻¹)) ∧
      (GlobalTheory.WeylGL.IntM m.2 ∧ GlobalTheory.WeylGL.IntM ((GlobalTheory.WeylGL.tor h0 fun _ => 1) * m.2⁻¹)) := by sorry
