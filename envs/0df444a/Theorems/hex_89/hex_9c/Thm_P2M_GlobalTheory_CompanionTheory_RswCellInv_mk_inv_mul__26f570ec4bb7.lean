-- Prove2me | Theorems.hex_89.hex_9c.Thm_P2M_GlobalTheory_CompanionTheory_RswCellInv_mk_inv_mul__26f570ec4bb7
-- name    : P2M_GlobalTheory_CompanionTheory_RswCellInv_mk_inv_mul__26f570ec4bb7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:36:32.27776+00:00
-- url     : https://prove2.me/theorems/899cdb68-fe54-5e83-97ac-7882b991817e
-- title:
--   P2 M Global Theory Companion Theory Rsw Cell Inv mk inv mul  26f570ec4bb7: P2 M Global Theory Companion Theory Rsw Cell Inv mk inv mul  26f570ec4bb7
-- statement:
--   The P2 M Global Theory Companion Theory Rsw Cell Inv mk inv mul  26f570ec4bb7 construction uses the P2 M Global Theory Companion Theory Rsw Cell Inv mk inv mul  26f570ec4bb7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSmulQuot.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSmulQuot.lean#L15-L18

import Mathlib
import Definitions.hex_16.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellAbs
import Definitions.hex_0c.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSmulQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RswCellInv
open PositivityTheory.Rg.Rsw.Cell
variable {G : Type} [Group G] [TopologicalSpace G]

theorem P2M_GlobalTheory_CompanionTheory_RswCellInv_mk_inv_mul__26f570ec4bb7 {P : Subgroup G} {p : G} (hp : p ∈ P) (g : G) :
    (QuotientGroup.mk (p * g)⁻¹ : G ⧸ P) = QuotientGroup.mk g⁻¹ := by sorry

alias «GlobalTheory».«CompanionTheory».«RswCellInv».«mk_inv_mul'» := P2M_GlobalTheory_CompanionTheory_RswCellInv_mk_inv_mul__26f570ec4bb7
