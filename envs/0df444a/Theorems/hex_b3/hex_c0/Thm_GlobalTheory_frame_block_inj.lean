-- Prove2me | Theorems.hex_b3.hex_c0.Thm_GlobalTheory_frame_block_inj
-- name    : GlobalTheory.frame_block_inj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:50:36.016032+00:00
-- url     : https://prove2.me/theorems/b3c0db8e-1d85-51f9-96fa-67e9bbe4384b
-- title:
--   Global Theory: frame block inj
-- statement:
--   The Global Theory construction uses the frame block inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameActionMulEquivFiniteAdelicUnitary.lean#L37-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameActionMulEquivFiniteAdelicUnitary.lean#L37-L47

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_f4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryStabiliserOrthogonalSummand
import Definitions.hex_6c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnWittFrameBasisBlockGramStatement
import Definitions.hex_ab.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameActionMulEquivFiniteAdelicUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory
variable {R R' : Type} [CommRing R] [CommRing R']
  {N ι κ : Type} [Fintype N] [DecidableEq N] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {Q : Matrix N (ι ⊕ κ) R} {Qi : Matrix (ι ⊕ κ) N R}

theorem GlobalTheory.frame_block_inj (h2 : Qi * Q = 1) {y y' : Matrix ι ι R}
    (hc : ∀ l j, (Q * Matrix.fromBlocks y 0 0 (1 : Matrix κ κ R)) l (Sum.inl j) =
      (Q * Matrix.fromBlocks y' 0 0 (1 : Matrix κ κ R)) l (Sum.inl j)) : y = y' := by sorry
