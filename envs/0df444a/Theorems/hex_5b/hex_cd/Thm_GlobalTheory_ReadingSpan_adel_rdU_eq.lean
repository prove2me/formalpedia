-- Prove2me | Theorems.hex_5b.hex_cd.Thm_GlobalTheory_ReadingSpan_adel_rdU_eq
-- name    : GlobalTheory.ReadingSpan.adel_rdU_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:59:16.985662+00:00
-- url     : https://prove2.me/theorems/5bcd48ae-c516-5586-a65e-e3bffc740954
-- title:
--   Reading Span: adel rd U eq
-- statement:
--   The Reading Span construction uses the adel rd U eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankLeOfAntilinear.lean#L57-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankLeOfAntilinear.lean#L57-L63

import Mathlib
import Definitions.hex_37.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFormsFiniteDimensionalOf
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeEqBasis
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_a6.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAntilinear
import Definitions.hex_b4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormAdelicFunctionsIndependentGoodEmbedding
import Definitions.hex_5a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicCuspFormOfExtremalVectorMultiplicityStatement
import Definitions.hex_d8.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundedSectionOfBoundedHolomorphicFormStatement
import Definitions.hex_09.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHolomorphicCuspFormOfAdelicConstantTermsZeroStatement
import Definitions.hex_56.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreDictionaryGoodAtGoodEmbeddingStatement
import Definitions.hex_c4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicShapeIntegralWeightGoodEmbedding
import Definitions.hex_42.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicCuspSectionsLeSpanAlgebraicCuspForms
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertModelConjugationAntilinearBijectionStatement
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLeOfAntilinear
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ReadingSpan

theorem GlobalTheory.ReadingSpan.adel_rdU_eq {D : D7} (T : CoreJ D) {j : ℕ} {σ : T.Q.c.F →+* ℂ} {W : HSp D} (hV : T.V j σ = W)
    (a : (D.host.E →+* ℂ) × ℕ → ℕ) (f : T.R j) :
    adel W (castDict hV (T.dict j σ)) (muPin W (castDict hV (T.dict j σ)) (castDict hV (T.mu j σ)) (T.cE j σ))
      (rdU (T.U j σ) f) = ((lieFac (T.Q.Dw j) (xiR D) a : ℝ) : ℂ)⁻¹ • phiC T hV a f := by sorry
