-- Prove2me | Theorems.hex_d9.hex_9e.Thm_GlobalTheory_SpanFamily_holSub0_le_span_cuspA_of_lastPos
-- name    : GlobalTheory.SpanFamily.holSub0_le_span_cuspA_of_lastPos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T07:11:41.863628+00:00
-- url     : https://prove2.me/theorems/d99e8277-a3f9-5ca4-add6-782aae72d511
-- title:
--   Span Family: hol Sub0 le span cusp A of last Pos
-- statement:
--   The Span Family construction uses the hol Sub0 le span cusp A of last Pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSectionFamilyNoCommonZeroLargeWeight.lean#L19-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSectionFamilyNoCommonZeroLargeWeight.lean#L19-L35

import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_42.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicCuspSectionsLeSpanAlgebraicCuspForms
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemHolSubIff
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_3f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FramedPointEvalNaturalWeightScaling
import Definitions.hex_71.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDominantWeightCuspSectionsNoCommonZeroStatement
import Definitions.hex_99.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSectionFamilyNoCommonZeroLargeWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.Member GlobalTheory.CompRat GlobalTheory.FinalJoin
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SpanFamily
set_option maxHeartbeats 1000000

theorem GlobalTheory.SpanFamily.holSub0_le_span_cuspA_of_lastPos : ∀ (D : D7) (T : CoreJ D), LawsJ T → ∀ j, Formalism.L2.Pj.InR D j → ∀ σ : T.Q.c.F →+* ℂ, GoodEmb T.Q.c σ →
    ∀ (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ), Dom a n → LastPos (T.Q.Dw j) a →
    4 * (Module.finrank ℚ D.host.E * D.R.r) + 4 ≤ n →
    Formalism.L2.Pj.holSub0 (T.U j σ).X (laU (T.U j σ) a n) ≤
      Submodule.span ℂ (rdU (T.U j σ) '' (T.cuspA j a n : Set (T.R j))) := by sorry
