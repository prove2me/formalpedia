-- Prove2me | Theorems.hex_a7.hex_d5.Thm_GlobalTheory_SEquivOfRat_ratM_det
-- name    : GlobalTheory.SEquivOfRat.ratM_det
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:03:51.447894+00:00
-- url     : https://prove2.me/theorems/a7d5f9ff-5c70-56b0-9c0b-d69117f1df4a
-- title:
--   SEquiv Of Rat: rat M det
-- statement:
--   The SEquiv Of Rat construction uses the rat M det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryKottwitzEquivalence.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryKottwitzEquivalence.lean#L10-L14

import Mathlib
import Definitions.hex_3a.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EmbGLMemRealSU_dd53fabb718cd1c0
import Definitions.hex_39.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryKottwitzEquivalence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.SEquivOfRat
open Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol IsDedekindDomain

theorem GlobalTheory.SEquivOfRat.ratM_det {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (γ : Matrix (Fin r) (Fin r) E) :
    (ratM (maximalRealSubfield E) γ).det = (1 : FiniteAdeleRing (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) ⊗ₜ γ.det := by sorry
