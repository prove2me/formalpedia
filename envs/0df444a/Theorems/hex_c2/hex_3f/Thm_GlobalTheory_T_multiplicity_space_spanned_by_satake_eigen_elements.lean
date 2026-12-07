-- Prove2me | Theorems.hex_c2.hex_3f.Thm_GlobalTheory_T_multiplicity_space_spanned_by_satake_eigen_elements
-- name    : GlobalTheory.T.multiplicity_space_spanned_by_satake_eigen_elements
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:58:59.340491+00:00
-- url     : https://prove2.me/theorems/c23f82ef-916f-5466-85e5-5c40b0526607
-- title:
--   T: multiplicity space spanned by satake eigen elements
-- statement:
--   The T construction uses the multiplicity space spanned by satake eigen elements property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MultiplicitySpaceSpannedBySatakeEigenElementsStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MultiplicitySpaceSpannedBySatakeEigenElementsStatement.lean#L11-L12

import Mathlib
import Definitions.hex_de.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MultiplicitySpaceSpannedBySatakeEigenElements
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_3a.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MultiplicitySpaceSpannedBySatakeEigenElementsStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.multiplicity_space_spanned_by_satake_eigen_elements : GlobalTheory.Published.CuspRapidDecay → ∀ D : D7, FinDim D → MetEx D → LevFacts D → EigSpan D := by sorry
