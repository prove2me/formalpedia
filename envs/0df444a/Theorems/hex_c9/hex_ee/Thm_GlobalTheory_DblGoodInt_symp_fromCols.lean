-- Prove2me | Theorems.hex_c9.hex_ee.Thm_GlobalTheory_DblGoodInt_symp_fromCols
-- name    : GlobalTheory.DblGoodInt.symp_fromCols
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:07:23.957315+00:00
-- url     : https://prove2.me/theorems/c9ee87b7-c43b-57d7-bbd2-97420f950d93
-- title:
--   Dbl Good Int: symp from Cols
-- statement:
--   The Dbl Good Int construction uses the symp from Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilEigenBijectivePairedModels.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilEigenBijectivePairedModels.lean#L33-L39

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
import Definitions.hex_80.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMapApply
import Definitions.hex_7c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMapPartRightEquivariant
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_25.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationGoodModelsIntertwineStatement
import Definitions.hex_c8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameConjMapStatement
import Definitions.hex_bd.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartRightStatement
import Definitions.hex_6f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartLeftStatement
import Definitions.hex_31.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerPreservesAdelicSchwartzStatement
import Definitions.hex_df.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenBijectivePairStatement
import Definitions.hex_2a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFourierRightIsometryL2Statement
import Definitions.hex_d7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFourierLeftIsometryL2Statement
import Definitions.hex_60.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationAutomorphismCommutesSchwartzStatement
import Definitions.hex_de.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenBijectivePairedModels
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeilTr MeasureTheory
open GlobalTheory.DoublingEv
open scoped Matrix ENNReal
noncomputable section
open GlobalTheory GlobalTheory.DblGoodInt
variable {R : Type} [CommRing R] [Invertible (2 : R)] {E : Type} [CommRing E] [Algebra R E] {c : E →ₐ[R] E}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {κ : Type} [Fintype κ]
  {ξ : E} {JA : Matrix α α E} {JB : Matrix β β E}

theorem GlobalTheory.DblGoodInt.symp_fromCols {d : Darboux (symp c ξ JA JB) κ} {dd : Darboux (symp c ξ JA (dbl JB)) (κ ⊕ κ)}
    (h : IsDblCoord c ξ JA JB d dd) (w₁ w₂ w₁' w₂' : Matrix α β E) :
    symp c ξ JA (dbl JB) (Matrix.fromCols w₁ w₂) (Matrix.fromCols w₁' w₂') =
      symp c ξ JA JB w₁ w₁' - symp c ξ JA JB w₂ w₂' := by sorry
