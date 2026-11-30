-- Prove2me | Theorems.hex_ae.hex_fa.Thm_P2M_GlobalTheory_T_hilbert90_sUnits_kummer__b1f16e81bbff
-- name    : P2M_GlobalTheory_T_hilbert90_sUnits_kummer__b1f16e81bbff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:33:15.007996+00:00
-- url     : https://prove2.me/theorems/aefa0775-43b7-51aa-b942-67581770952c
-- title:
--   P2 M Global Theory T hilbert90 s Units kummer  b1f16e81bbff: P2 M Global Theory T hilbert90 s Units kummer  b1f16e81bbff
-- statement:
--   The P2 M Global Theory T hilbert90 s Units kummer  b1f16e81bbff construction uses the P2 M Global Theory T hilbert90 s Units kummer  b1f16e81bbff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/Hilbert90SUnitsKummerStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/Hilbert90SUnitsKummerStatement.lean#L7-L8

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_Hilbert90SUnitsKummer
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_42.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_Hilbert90SUnitsKummerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_hilbert90_sUnits_kummer__b1f16e81bbff : ∀ (p : ℕ) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ζ δ : F) (θ : E) (σ : E ≃ₐ[F] E), IsKum p ζ δ θ σ → ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (SE : Finset (HeightOneSpectrum (𝓞 E))), (∀ w : HeightOneSpectrum (𝓞 E), w ∈ SE ↔ w.under (𝓞 F) ∈ S) → AdmP p F S → (∀ v, v ∉ S → v.valuation F δ = 1) → ∀ u : Eˣ, u ∈ sUnits E SE → ∏ i ∈ Finset.range p, σ^[i] (u : E) = 1 → ∃ y : Eˣ, y ∈ sUnits E SE ∧ (u : E) = σ y / y := by sorry

alias «GlobalTheory».«T».«hilbert90_sUnits_kummer'» := P2M_GlobalTheory_T_hilbert90_sUnits_kummer__b1f16e81bbff
