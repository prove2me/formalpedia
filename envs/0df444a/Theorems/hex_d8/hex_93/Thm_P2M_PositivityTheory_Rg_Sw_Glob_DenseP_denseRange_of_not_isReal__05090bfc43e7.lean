-- Prove2me | Theorems.hex_d8.hex_93.Thm_P2M_PositivityTheory_Rg_Sw_Glob_DenseP_denseRange_of_not_isReal__05090bfc43e7
-- name    : P2M_PositivityTheory_Rg_Sw_Glob_DenseP_denseRange_of_not_isReal__05090bfc43e7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:32:12.292297+00:00
-- url     : https://prove2.me/theorems/d8931d2f-c9ec-5f03-8d02-522db538dd96
-- title:
--   P2 M Positivity Theory Rg Sw Glob Dense P dense Range of not is Real  05090bfc43e7: P2 M Positivity Theory Rg Sw Glob Dense P dense Range of not is Real  05090bfc43e7
-- statement:
--   The P2 M Positivity Theory Rg Sw Glob Dense P dense Range of not is Real  05090bfc43e7 construction uses the P2 M Positivity Theory Rg Sw Glob Dense P dense Range of not is Real  05090bfc43e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DenseC.lean#L21-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DenseC.lean#L21-L38

import Definitions.hex_6d.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DenseB
import Definitions.hex_e7.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_ContinuousAtMN
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_e7.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharDual
import Definitions.hex_d4.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DenseC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology
open scoped Matrix TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.StdUnn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.DenseP
open Formalism.IndefR.Eqv (psiT psiT_inclR)
variable {D : D7} {n : ℕ}

theorem P2M_PositivityTheory_Rg_Sw_Glob_DenseP_denseRange_of_not_isReal__05090bfc43e7 {K : Type} [Field K] (σ : K →+* ℂ)
    (h : ¬ NumberField.ComplexEmbedding.IsReal σ) : DenseRange σ := by sorry

alias «PositivityTheory».«Rg».«Sw».«Glob».«DenseP».«denseRange_of_not_isReal'» := P2M_PositivityTheory_Rg_Sw_Glob_DenseP_denseRange_of_not_isReal__05090bfc43e7
