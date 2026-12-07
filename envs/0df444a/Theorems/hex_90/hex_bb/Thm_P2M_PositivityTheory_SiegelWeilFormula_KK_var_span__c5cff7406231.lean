-- Prove2me | Theorems.hex_90.hex_bb.Thm_P2M_PositivityTheory_SiegelWeilFormula_KK_var_span__c5cff7406231
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KK_var_span__c5cff7406231
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:14:44.619853+00:00
-- url     : https://prove2.me/theorems/90bbe8b4-46e6-562c-8f7d-eb2013340c6e
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KK var span  c5cff7406231: P2 M Positivity Theory Siegel Weil Formula KK var span  c5cff7406231
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KK var span  c5cff7406231 construction uses the P2 M Positivity Theory Siegel Weil Formula KK var span  c5cff7406231 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/ExistsAtPlace.lean#L55-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/ExistsAtPlace.lean#L55-L125

import Definitions.hex_47.hex_ec.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_FirstFrameHalfEqMul
import Definitions.hex_f7.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_ExistsAtPlace
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open Matrix
variable {d : SD σ}

theorem P2M_PositivityTheory_SiegelWeilFormula_KK_var_span__c5cff7406231 (R : RD d) (w : InfinitePlace F) (k : Fin d.m × Fin d.n × Bool) :
    ∃ (Z₁ Z₂ : Mx F E d.m d.n) (c₁ c₂ : ℂ), At (evI F) Z₁ ∧ At (evI F) Z₂ ∧
      ∀ X, evX (MvPolynomial.X k) (R.loc w X) = c₁ * (mZ d Z₁ X : ℂ) + c₂ * (mZ d Z₂ X : ℂ) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KK».«var_span'» := P2M_PositivityTheory_SiegelWeilFormula_KK_var_span__c5cff7406231
