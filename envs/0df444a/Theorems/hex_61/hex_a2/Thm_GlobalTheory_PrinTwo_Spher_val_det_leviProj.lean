-- Prove2me | Theorems.hex_61.hex_a2.Thm_GlobalTheory_PrinTwo_Spher_val_det_leviProj
-- name    : GlobalTheory.PrinTwo.Spher.val_det_leviProj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:56:17.787648+00:00
-- url     : https://prove2.me/theorems/61a25d5b-b182-45a3-90e9-b4a044df73f2
-- title:
--   Spher: val det levi Proj
-- statement:
--   The Spher construction uses the val det levi Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedPrincipalSeriesNonzeroAtOne.lean#L43-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedPrincipalSeriesNonzeroAtOne.lean#L43-L51

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_89.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsBiequivariant
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_78.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedPrincipalSeriesNonzeroAtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.Spher
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
local notation "E₂" => two (stdSum (rfl : 1 + 1 = 1 + 1))

theorem GlobalTheory.PrinTwo.Spher.val_det_leviProj (p : parab k E₂) (b : Bool) : ∃ i : Fin (1 + 1),
    ((GeneralLinearGroup.det (leviProj k E₂ p b) : kˣ) : k) = (p : GL (Fin (1 + 1)) k).val i i := by sorry
