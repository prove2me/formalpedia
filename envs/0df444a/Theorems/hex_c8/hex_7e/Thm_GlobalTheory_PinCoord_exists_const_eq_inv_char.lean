-- Prove2me | Theorems.hex_c8.hex_7e.Thm_GlobalTheory_PinCoord_exists_const_eq_inv_char
-- name    : GlobalTheory.PinCoord.exists_const_eq_inv_char
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:27:01.643174+00:00
-- url     : https://prove2.me/theorems/c87e85b0-638b-5392-a1d6-10221d3ec582
-- title:
--   Pin Coord: exists const eq inv char
-- statement:
--   The Pin Coord construction uses the exists const eq inv char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstEqInvChar.lean#L127-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstEqInvChar.lean#L127-L202

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_59.hex_50.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HalvesFreeAndAdjoint
import Definitions.hex_fc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEmbeddingIdealLevel
import Definitions.hex_33.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDataLevelForms
import Definitions.hex_be.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstEqInvChar
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.DIV Formalism.IndefR.Datum
open scoped Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.PinCoord

theorem GlobalTheory.PinCoord.exists_const_eq_inv_char : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (n : ℕ) (d : DeltaDat Xo c n), d.IsLev → ∀ (ph : (Fin n → LaJ Xo c d) → c.F) (ψ : (LaI Xo c d ≃ₗ[𝓞 E] LaI Xo c d) →* c.Fˣ) (xJ : Fin n → LaJ Xo c d), d.PhiPin ph ψ xJ → ∀ (r : ℕ), Dw.p + Dw.q = r → r ≤ n → ∀ (Q : Finset (Pl E)) (ξ : ∀ P : Pl E, (kP P)ˣ →* ℂˣ) (ρ : ∀ P : Pl E, Fin r → Dw.La →+ kP P), (∀ (P : Pl E) (a : Fin r) (t : 𝓞 E) (x : Dw.La), ρ P a (t • x) = Ideal.Quotient.mk P.asIdeal (H.bar t) * ρ P a x) → (∀ x : Dw.La, x ∈ (d.I.map (H.bar : 𝓞 E →+* 𝓞 E) • ⊤ : Submodule (𝓞 E) Dw.La) ↔ ∀ P ∈ Q, ∀ a, ρ P a x = 0) → (∀ t : ∀ P : Pl E, Fin r → kP P, ∃ x, ∀ P ∈ Q, ∀ a, ρ P a x = t P a) → (∀ k : LaI Xo c d ≃ₗ[𝓞 E] LaI Xo c d, ∃ (f : Dw.La →ₗ[𝓞 E] Dw.La) (y : ∀ P : Pl E, GL (Fin r) (kP P)), (∀ x, (Submodule.Quotient.mk (f x) : LaI Xo c d) = k (Submodule.Quotient.mk x)) ∧ (∀ x x', (d.pd : ℤ) ∣ Dw.EF (f x) (f x') - Dw.EF x x') ∧ (∀ P ∈ Q, ∀ x : Fin n → Dw.La, (Matrix.of fun b a => ρ P a (x b)) = (Matrix.of fun b a => ρ P a (f (x b))) * (y P).val) ∧ (((ψ k : c.Fˣ) : c.F) : ℂ) = ∏ P ∈ Q, ((ξ P (Matrix.GeneralLinearGroup.det (y P)) : ℂˣ) : ℂ)) → ∃ u : ∀ P : Pl E, (kP P)ˣ, ∀ x : Fin n → Dw.La, (if h : ∀ P ∈ Q, IsUnit (topL r (Matrix.of fun b a => ρ P a (x b))).det then ∏ P ∈ Q.attach, (((ξ P.1 (h P.1 P.2).unit)⁻¹ : ℂˣ) : ℂ) else 0) = (∏ P ∈ Q, (((ξ P (u P))⁻¹ : ℂˣ) : ℂ)) * ((ph (fun b => Submodule.Quotient.mk (x b)) : c.F) : ℂ) := by sorry
