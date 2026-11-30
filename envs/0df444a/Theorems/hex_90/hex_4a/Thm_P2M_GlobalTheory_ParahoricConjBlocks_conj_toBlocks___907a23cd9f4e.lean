-- Prove2me | Theorems.hex_90.hex_4a.Thm_P2M_GlobalTheory_ParahoricConjBlocks_conj_toBlocks___907a23cd9f4e
-- name    : P2M_GlobalTheory_ParahoricConjBlocks_conj_toBlocks___907a23cd9f4e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:29:47.9918+00:00
-- url     : https://prove2.me/theorems/904a0ffd-cf98-598b-a80b-0b8b30772c6d
-- title:
--   P2 M Global Theory Parahoric Conj Blocks conj to Blocks   907a23cd9f4e: P2 M Global Theory Parahoric Conj Blocks conj to Blocks   907a23cd9f4e
-- statement:
--   The P2 M Global Theory Parahoric Conj Blocks conj to Blocks   907a23cd9f4e construction uses the P2 M Global Theory Parahoric Conj Blocks conj to Blocks   907a23cd9f4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ValTwoBlockParahoricInfTorusConjBlockwise.lean#L160-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ValTwoBlockParahoricInfTorusConjBlockwise.lean#L160-L166

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_4d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
noncomputable section
open GlobalTheory GlobalTheory.ParahoricConjBlocks
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] (ϖ : kˣ) (e : D → ℤ)
  (x : Matrix (A ⊕ D) (A ⊕ D) k)

theorem P2M_GlobalTheory_ParahoricConjBlocks_conj_toBlocks___907a23cd9f4e :
    (((mtor (A := A) ϖ e)⁻¹.val * x * (mtor (A := A) ϖ e).val : Matrix (A ⊕ D) (A ⊕ D) k)).toBlocks₁₁ =
      x.toBlocks₁₁ := by sorry

alias «GlobalTheory».«ParahoricConjBlocks».«conj_toBlocks₁₁» := P2M_GlobalTheory_ParahoricConjBlocks_conj_toBlocks___907a23cd9f4e
