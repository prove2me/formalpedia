-- Prove2me | Theorems.hex_da.hex_4a.Thm_GlobalTheory_LocFlat_CellSupport_opE_const_mul
-- name    : GlobalTheory.LocFlat.CellSupport.opE_const_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:16:16.987508+00:00
-- url     : https://prove2.me/theorems/da4a5d6e-4307-5c3f-9e19-0b1fade890a5
-- title:
--   Cell Support: op E const mul
-- statement:
--   The Cell Support construction uses the op E const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FourierJacobiFlatMapSupportFiniteCells.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FourierJacobiFlatMapSupportFiniteCells.lean#L31-L37

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_cc.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatColumnMapEqRootExchangeOperatorTranslate
import Definitions.hex_3b.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalZetaIntegralOpenSubgroup
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_1f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiFlatMapSupportFiniteCells
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx
open GlobalTheory GlobalTheory.LocFlat GlobalTheory.LocFlat.CellSupport
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.LocFlat.CellSupport.opE_const_mul [MeasurableSpace k] [BorelSpace k] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] {c : ℕ} (ψ : AddChar k Circle) (ν : Measure k) (p : ℕ) (s : ℂ)
    (Ψ : Matrix (n ⊕ Fin c) (n' ⊕ Fin (c + 1)) k → ℂ) (x₀ : Matrix n n' k) :
    opE ψ ν p (fun z => s * Ψ z) x₀ = s * opE ψ ν p Ψ x₀ := by sorry
