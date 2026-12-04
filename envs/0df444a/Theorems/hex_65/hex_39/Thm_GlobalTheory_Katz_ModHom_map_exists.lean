-- Prove2me | Theorems.hex_65.hex_39.Thm_GlobalTheory_Katz_ModHom_map_exists
-- name    : GlobalTheory.Katz.ModHom.map_exists
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:55:04.260637+00:00
-- url     : https://prove2.me/theorems/65398bbe-5667-585f-987e-7d9e866a1128
-- title:
--   Mod Hom: map exists
-- statement:
--   The Mod Hom construction uses the map exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapExists.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapExists.lean#L54-L56

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_63.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmPullbackTeichmullerLiftStatement
import Definitions.hex_80.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralReducingToMvPowerSeriesSubstStatement
import Definitions.hex_71.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section

theorem GlobalTheory.Katz.ModHom.map_exists : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (d e : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k) (ν : Fin e → MvPowerSeries (Fin e ⊕ Fin e) k) (hμ : IsLaw μ) (hν : IsLaw ν) (φ : Fin e → MvPowerSeries (Fin d) k), IsHom μ ν φ → ∃ m : Mod p hν →ₗ[WittVector p k] Mod p hμ, ∀ f : quasiLog p hν, ∃ g : quasiLog p hμ, g.1 = subst (fun j => Katz.lift p (φ j)) f.1 ∧ m (Submodule.Quotient.mk f) = Submodule.Quotient.mk g := by sorry
