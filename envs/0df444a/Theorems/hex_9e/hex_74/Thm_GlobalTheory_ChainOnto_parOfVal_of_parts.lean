-- Prove2me | Theorems.hex_9e.hex_74.Thm_GlobalTheory_ChainOnto_parOfVal_of_parts
-- name    : GlobalTheory.ChainOnto.parOfVal_of_parts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:56:55.430015+00:00
-- url     : https://prove2.me/theorems/9e74ddd5-7ae3-59d3-8d84-b2eb6ff6938a
-- title:
--   Chain Onto: par Of Val of parts
-- statement:
--   The Chain Onto construction uses the par Of Val of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeckeParametersOfElementFromOneNonzeroValue.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeckeParametersOfElementFromOneNonzeroValue.lean#L12-L15

import Mathlib
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_49.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainEigenPartHasHeckeParametersStatement
import Definitions.hex_6a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StageCuspFormValueMemFullSphericalHeckeEigenpartStatement
import Definitions.hex_12.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeParametersOfElementFromOneNonzeroValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.ChainOnto.parOfVal_of_parts : GlobalTheory.Published.CuspRapidDecay → ∀ D : D7, MetEx D → LevFacts D → ParOfVal D := by sorry
