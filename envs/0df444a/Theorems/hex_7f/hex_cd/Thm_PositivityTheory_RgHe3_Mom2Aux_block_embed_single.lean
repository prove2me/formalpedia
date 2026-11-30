-- Prove2me | Theorems.hex_7f.hex_cd.Thm_PositivityTheory_RgHe3_Mom2Aux_block_embed_single
-- name    : PositivityTheory.RgHe3.Mom2Aux.block_embed_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T14:34:02.89218+00:00
-- url     : https://prove2.me/theorems/7fcdbf4c-ffe1-57f5-8494-c3dcdf23ee0c
-- title:
--   Mom2 Aux: block embed single
-- statement:
--   The Mom2 Aux construction uses the block embed single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/TraceSingleMoments/SecondMomentOfBounds.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/TraceSingleMoments/SecondMomentOfBounds.lean#L16-L22

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_27.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_KhwLowKSubRootEqZero
import Definitions.hex_8b.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_TraceSingleMoments_SecondMomentOfBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.UnitaryDecomposition PositivityTheory.RgHe
open PositivityTheory.RgHe3.Mom2Aux

theorem PositivityTheory.RgHe3.Mom2Aux.block_embed_single {n : ℕ} (e : Fin n ⊕ Unit ≃ Fin (n + 1)) (a b : Fin n) :
    blk0 e (Matrix.single a b (1 : ℂ)) = Matrix.single (e (Sum.inl a)) (e (Sum.inl b)) 1 := by sorry
