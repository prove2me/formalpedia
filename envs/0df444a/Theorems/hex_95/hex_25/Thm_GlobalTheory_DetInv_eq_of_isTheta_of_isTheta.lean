-- Prove2me | Theorems.hex_95.hex_25.Thm_GlobalTheory_DetInv_eq_of_isTheta_of_isTheta
-- name    : GlobalTheory.DetInv.eq_of_isTheta_of_isTheta
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:42:55.988854+00:00
-- url     : https://prove2.me/theorems/95256b05-2cb6-545f-aa46-da80b3c8e3e4
-- title:
--   Det Inv: eq of is Theta of is Theta
-- statement:
--   The Det Inv construction uses the eq of is Theta of is Theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrEmbeddingRingHomProperty.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrEmbeddingRingHomProperty.lean#L10-L17

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomsDvrCardEqFinrank
import Definitions.hex_18.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeLatticeElementPropertyStatement
import Definitions.hex_45.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrEmbeddingRingHomProperty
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

theorem GlobalTheory.DetInv.eq_of_isTheta_of_isTheta {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] {Λ : Type} [CommRing Λ] [Algebra ℤ_[p] Λ]
    {σ : Λ →+* O} {f g : RL p O Λ →+* O} (hf : IsTheta σ f) (hg : IsTheta σ g) : f = g := by sorry
