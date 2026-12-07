-- Prove2me | Theorems.hex_d4.hex_df.Thm_GlobalTheory_QpChar_exists_T_pow_lt
-- name    : GlobalTheory.QpChar.exists_T_pow_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:01:12.371176+00:00
-- url     : https://prove2.me/theorems/d4df4705-b495-5aed-9767-53a4e61f022a
-- title:
--   Qp Char: exists T pow lt
-- statement:
--   The Qp Char construction uses the exists T pow lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsRingEquivPadicOfResidueCardUniformizer.lean#L263-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsRingEquivPadicOfResidueCardUniformizer.lean#L263-L268

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_70.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRingEquivPadicOfResidueCardUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl ValuativeRel NumberField
open GlobalTheory GlobalTheory.QpChar
open IsLocalRing Filter Topology
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {T : ℕ} [hT : Fact T.Prime]

theorem GlobalTheory.QpChar.exists_T_pow_lt (hirr : Irreducible (T : 𝒪[k])) (γ : ValueGroupWithZero k) (hγ : γ ≠ 0) :
    ∃ n : ℕ, valuation k (T : k) ^ n < γ := by sorry
