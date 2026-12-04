-- Prove2me | Theorems.hex_7c.hex_a3.Thm_GlobalTheory_Cong_eq_of_linApprox
-- name    : GlobalTheory.Cong.eq_of_linApprox
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:19:28.966489+00:00
-- url     : https://prove2.me/theorems/7ca39503-f928-5072-9edd-3549f814ec3e
-- title:
--   Cong: eq of lin Approx
-- statement:
--   The Cong construction uses the eq of lin Approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/EllipticCurveLevels/ClosedAtLConclusionOfMem.lean#L177-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/EllipticCurveLevels/ClosedAtLConclusionOfMem.lean#L177-L228

import Mathlib
import Definitions.hex_c2.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsWeight
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_97.hex_fe.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_ClosedAtLConclusionOfMem
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.Cong
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] [IsCMField E] {l : ℕ} [Fact l.Prime] {a : ℕ}

theorem GlobalTheory.Cong.eq_of_linApprox {k k' Γ : Type} [NormedField k] [NormedField k'] [IsUltrametricDist k'] [Group Γ] {a : ℕ}
    (ha : (a : k) ≠ 0) (σ : k →+* k') (hσ : ∀ x, ‖σ x‖ = ‖x‖) {r : Γ →* GL (Fin a) k} {C : Set (Γ →* GL (Fin a) k)}
    (hr : LinApprox r C) (B : ℝ) (α β : k')
    (hx : ∀ s : Finset (Γ →* GL (Fin a) k), (s : Set (Γ →* GL (Fin a) k)) ⊆ C → ∃ x : Γ →₀ k', (∀ g, ‖x g‖ ≤ B) ∧
      x.sum (fun g c => c * σ (trc r g)) = α ∧ ∀ ρ ∈ s, x.sum (fun g c => c * σ (trc ρ g)) = β) : α = β := by sorry
