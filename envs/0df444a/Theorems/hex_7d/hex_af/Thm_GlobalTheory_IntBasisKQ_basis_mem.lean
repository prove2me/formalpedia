-- Prove2me | Theorems.hex_7d.hex_af.Thm_GlobalTheory_IntBasisKQ_basis_mem
-- name    : GlobalTheory.IntBasisKQ.basis_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:03:40.795742+00:00
-- url     : https://prove2.me/theorems/7dafa756-fa29-533a-8810-7ae329a3bea0
-- title:
--   Int Basis KQ: basis mem
-- statement:
--   The Int Basis KQ construction uses the basis mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisIntKQ.lean#L91-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisIntKQ.lean#L91-L94

import Mathlib
import Definitions.hex_43.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchMu
import Definitions.hex_1b.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsD
import Definitions.hex_59.hex_d4.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrExtC
import Definitions.hex_5a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisIntKQ
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.BCFL
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.IntBasisKQ
variable (p : ℕ) [Fact p.Prime]
variable {A B : Type} [CommRing A] [Algebra ℚ_[p] A] [CommRing B] [Algebra ℚ_[p] B]
  {ι κ : Type} [Fintype ι] [Fintype κ] (β : Module.Basis ι ℚ_[p] A) (γ : Module.Basis κ ℚ_[p] B)
  (OA : Subring A) (OB : Subring B)
variable {p β γ}
variable {OA OB}

theorem GlobalTheory.IntBasisKQ.basis_mem (hA : ∀ x, x ∈ OA ↔ ∀ i, ‖β.repr x i‖ ≤ 1) (i : ι) : β i ∈ OA := by sorry
