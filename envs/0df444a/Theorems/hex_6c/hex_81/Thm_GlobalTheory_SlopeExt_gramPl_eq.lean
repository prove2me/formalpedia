-- Prove2me | Theorems.hex_6c.hex_81.Thm_GlobalTheory_SlopeExt_gramPl_eq
-- name    : GlobalTheory.SlopeExt.gramPl_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:46:20.715655+00:00
-- url     : https://prove2.me/theorems/6c81fd55-35aa-5648-ae4e-ce17cc11ba2b
-- title:
--   Slope Ext: gram Pl eq
-- statement:
--   The Slope Ext construction uses the gram Pl eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeSqSubLeSlopeSqSpan.lean#L162-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeSqSubLeSlopeSqSpan.lean#L162-L164

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_a1.hex_fc.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DeterminantCauchySchwarz
import Definitions.hex_ba.hex_2e.Def_Formalism_MeanHeightDescent_AverageDegreeBounds_GoodBadCut
import Definitions.hex_0a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeSlopeSqSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt Module TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.SlopeExt
variable {K V ι : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [Fintype ι]
  [DecidableEq ι] (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ) (v : InfinitePlace K) {j : ℕ}
  (e : Fin j → V)

theorem GlobalTheory.SlopeExt.gramPl_eq : Formalism.HN.gramPl b X v e = (cols b X v e)ᴴ * cols b X v e := by sorry
