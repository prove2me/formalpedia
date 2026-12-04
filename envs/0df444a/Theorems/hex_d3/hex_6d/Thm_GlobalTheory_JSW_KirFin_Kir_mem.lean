-- Prove2me | Theorems.hex_d3.hex_6d.Thm_GlobalTheory_JSW_KirFin_Kir_mem
-- name    : GlobalTheory.JSW.KirFin.Kir.mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:51:58.915515+00:00
-- url     : https://prove2.me/theorems/d36df8ba-e310-554f-9d89-a563d5682175
-- title:
--   Kir: mem
-- statement:
--   The Kir construction uses the mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqOnMirabolicFin.lean#L334-L379
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqOnMirabolicFin.lean#L334-L379

import Mathlib
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_49.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqOnMirabolicFin
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology GlobalTheory.SmGL GlobalTheory.Whittaker
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.KirFin
variable {F : Type} [NormedField F]
variable {m : ℕ}

theorem GlobalTheory.JSW.KirFin.Kir.mem [ProperSpace F] [IsUltrametricDist F] {ψ : AddChar F ℂ} (H : Kir ψ m)
    (𝒱 : Submodule ℂ (GL (Fin (m + 1)) F → ℂ)) (he : ∀ W ∈ 𝒱, Eqv ψ W) (hs : ∀ W ∈ 𝒱, Smo W)
    (ht : ∀ W ∈ 𝒱, ∀ p, (fun g => W (g * p)) ∈ 𝒱)
    (hm : ∀ W ∈ 𝒱, ∀ φ : (Fin (m + 1) → F) → ℂ, IsLocallyConstant φ → (fun h => φ (lr h) * W h) ∈ 𝒱)
    (h0 : ∃ W ∈ 𝒱, ∃ p, W p ≠ 0) {b : GL (Fin (m + 1)) F → ℂ} (hbe : Eqv ψ b) (hbs : Smo b)
    {C : Set (GL (Fin (m + 1)) F)} (hC : IsCompact C)
    (hb : ∀ p, b p ≠ 0 → ∃ u ∈ unipB F (Fin (m + 1)), u⁻¹ * p ∈ C) : b ∈ 𝒱 := by sorry
