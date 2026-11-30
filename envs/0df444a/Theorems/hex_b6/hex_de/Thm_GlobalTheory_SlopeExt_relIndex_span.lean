-- Prove2me | Theorems.hex_b6.hex_de.Thm_GlobalTheory_SlopeExt_relIndex_span
-- name    : GlobalTheory.SlopeExt.relIndex_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:43:26.164747+00:00
-- url     : https://prove2.me/theorems/b6de5955-87f5-52b5-8e8a-5916b7c23e07
-- title:
--   Slope Ext: rel Index span
-- statement:
--   The Slope Ext construction uses the rel Index span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeSqSubLeSlopeSqSpan.lean#L36-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeSqSubLeSlopeSqSpan.lean#L36-L80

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

theorem GlobalTheory.SlopeExt.relIndex_span {R S M W : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W] [Module S W] [IsScalarTower R S W]
    (l : M →ₗ[R] W) {j : ℕ} (e : Fin j → M) (he : LinearIndependent S fun k => l (e k)) (m : R)
    (hm : ∀ x : M, m • x = 0 → x = 0) (hme : ∀ x : M, m • x ∈ Submodule.span R (Set.range e)) :
    (Submodule.span S (Set.range fun k => l (e k))).toAddSubgroup.relIndex
        (Submodule.span S (Set.range l)).toAddSubgroup =
      Nat.card (S ⊗[R] (M ⧸ Submodule.span R (Set.range e))) := by sorry
