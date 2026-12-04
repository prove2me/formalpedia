-- Prove2me | Theorems.hex_c5.hex_10.Thm_GlobalTheory_ChiGrid_SumDual_hT_eq
-- name    : GlobalTheory.ChiGrid.SumDual.hT_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T13:41:11.839146+00:00
-- url     : https://prove2.me/theorems/c51075a6-3960-5f94-8198-77a1ad35e880
-- title:
--   Sum Dual: h T eq
-- statement:
--   The Sum Dual construction uses the h T eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntiDiagonalEpsilonGramMulVec.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntiDiagonalEpsilonGramMulVec.lean#L39-L48

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_a8.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiDiagonalEpsilonGramMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links GlobalTheory.ChiGrid
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChiGrid GlobalTheory.ChiGrid.SumDual
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.ChiGrid.SumDual.hT_eq (S : HSpace E) (x y : S.V) :
    S.hT x y = star (S.frame.equivFun x) ⬝ᵥ S.gram *ᵥ S.frame.equivFun y := by sorry
