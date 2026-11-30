-- Prove2me | Theorems.hex_88.hex_ec.Thm_GlobalTheory_DetInv_surjective_of_pow_mem_range
-- name    : GlobalTheory.DetInv.surjective_of_pow_mem_range
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:11:14.750061+00:00
-- url     : https://prove2.me/theorems/88ec67b2-586a-5527-94c5-9f753a6173f8
-- title:
--   Det Inv: surjective of pow mem range
-- statement:
--   The Det Inv construction uses the surjective of pow mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrAlphaDeterminantProperty.lean#L68-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrAlphaDeterminantProperty.lean#L68-L99

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_a6.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantFrameComparisonStatement
import Definitions.hex_6d.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaProjectionStatement
import Definitions.hex_3d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProjectionIntertwiningStatement
import Definitions.hex_17.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTensorExists
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomsDvrCardEqFinrank
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_24.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv

theorem GlobalTheory.DetInv.surjective_of_pow_mem_range {C V ι : Type} [Field C] [AddCommGroup V] [Module C V]
    [Finite ι] {N : ℕ} (Φ : V →ₗ[C] (ι → Fin N → C)) (x : ι → C) (hx : Function.Injective x)
    (h : ∀ (i : Fin N) (k : ℕ),
      (fun σ => (Pi.single i (x σ ^ k) : Fin N → C)) ∈ LinearMap.range Φ) :
    Function.Surjective Φ := by sorry
