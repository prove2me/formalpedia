-- Prove2me | Theorems.hex_d7.hex_c0.Thm_GlobalTheory_PosBaseChange_isProjOver_of_isPullback
-- name    : GlobalTheory.PosBaseChange.isProjOver_of_isPullback
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:33:06.061259+00:00
-- url     : https://prove2.me/theorems/d7c05035-65c7-5f35-92a3-a960e3598728
-- title:
--   Pos Base Change: is Proj Over of is Pullback
-- statement:
--   The Pos Base Change construction uses the is Proj Over of is Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemNonzeroLocusFormMap.lean#L205-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemNonzeroLocusFormMap.lean#L205-L207

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_9f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNonzeroLocusFormMap
import Theorems.hex_ee.hex_49.Thm_GlobalTheory_ProjSpace_isProjOver_of_isPullback
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory GlobalTheory.PosBaseChange
variable {k E : Type} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E] {X X' : Scheme.{0}} {f : X ⟶ Sp k}
  {f' : X' ⟶ Sp E} {π : X' ⟶ X} (H : IsPullback π f' f (spMap (algebraMap k E)))
include H
omit [FiniteDimensional k E]

theorem GlobalTheory.PosBaseChange.isProjOver_of_isPullback (hf : IsProjOver f) : IsProjOver f' := by sorry
