-- Prove2me | Theorems.hex_88.hex_76.Thm_GlobalTheory_PrinTwo_Spher_valuation_det_leviProj
-- name    : GlobalTheory.PrinTwo.Spher.valuation_det_leviProj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:56:06.743703+00:00
-- url     : https://prove2.me/theorems/8876e969-1add-41d6-99da-e9335fa054d6
-- title:
--   Spher: valuation det levi Proj
-- statement:
--   The Spher construction uses the valuation det levi Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedPrincipalSeriesNonzeroAtOne.lean#L53-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedPrincipalSeriesNonzeroAtOne.lean#L53-L64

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

theorem GlobalTheory.PrinTwo.Spher.valuation_det_leviProj (p : parab k E₂) (hp : (p : GL (Fin (1 + 1)) k) ∈ KO k (Fin (1 + 1)))
    (b : Bool) : valuation k ((GeneralLinearGroup.det (leviProj k E₂ p b) : kˣ) : k) = 1 := by sorry
