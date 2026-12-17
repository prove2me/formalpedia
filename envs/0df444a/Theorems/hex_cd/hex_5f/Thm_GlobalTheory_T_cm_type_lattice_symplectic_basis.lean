-- Prove2me | Theorems.hex_cd.hex_5f.Thm_GlobalTheory_T_cm_type_lattice_symplectic_basis
-- name    : GlobalTheory.T.cm_type_lattice_symplectic_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:59:40.281069+00:00
-- url     : https://prove2.me/theorems/cd5fded0-ee63-5815-aa97-d16cb75b9117
-- title:
--   T: cm type lattice symplectic basis
-- statement:
--   The T construction uses the cm type lattice symplectic basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeLatticeSymplecticBasisStatement.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeLatticeSymplecticBasisStatement.lean#L9-L16

import Mathlib
import Definitions.hex_be.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeLatticeSymplecticBasis
import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeLatticeSymplecticBasisStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cm_type_lattice_symplectic_basis : ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (F : Type) [Field F] [NumberField F], Nonempty (E →+* F) →
    ∀ (bar : 𝓞 E ≃+* 𝓞 E) (Φ : Set (E →+* F)),
    (∀ σ τ : E →+* F, (∀ α : 𝓞 E, τ (α : E) = σ ((bar α : 𝓞 E) : E)) → (σ ∈ Φ ↔ τ ∉ Φ)) →
    ∀ {N : ℕ} (ρ : 𝓞 E →+* Matrix (Fin N) (Fin N) ℤ) (J : Matrix (Fin N) (Fin N) ℤ), IsUnit J.det →
    (∀ α, (ρ α).transpose * J = J * ρ (bar α)) → ∀ p : ℕ, p.Prime →
    ∃ (n : ℕ) (P Q : Matrix (Fin N) (Fin N) F), n ≠ 0 ∧
      EigBasis ρ J (fun τ => if τ ∈ Φ then vDiff E p else 0) p n P Q := by sorry
