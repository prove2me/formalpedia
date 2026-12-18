-- Prove2me | Theorems.hex_68.hex_51.Thm_GlobalTheory_StableLatticeTriangular_exists_conj_of_bounded
-- name    : GlobalTheory.StableLatticeTriangular.exists_conj_of_bounded
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T12:15:41.539127+00:00
-- url     : https://prove2.me/theorems/68513ceb-6e03-5574-8a8a-3bad73869178
-- title:
--   Stable Lattice Triangular: exists conj of bounded
-- statement:
--   The Stable Lattice Triangular construction uses the exists conj of bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsUpperTriangularConjIntegralCompact.lean#L8-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsUpperTriangularConjIntegralCompact.lean#L8-L117

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_5e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUpperTriangularConjIntegralCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.StableLatticeTriangular

theorem GlobalTheory.StableLatticeTriangular.exists_conj_of_bounded {F : Type} [NormedField F] [IsUltrametricDist F] {Γ : Type} [Group Γ]
    (E : Subfield F) (hK : IsCompact {x : F | x ∈ E ∧ ‖x‖ ≤ 1})
    (r : Γ →* GL (Fin 2) F) (hE : ∀ g i j, (r g : Matrix (Fin 2) (Fin 2) F) i j ∈ E)
    (c : F) (hcE : c ∈ E) (hc0 : c ≠ 0)
    (hc : ∀ g i j, ‖(r g : Matrix (Fin 2) (Fin 2) F) i j * c‖ ≤ 1) :
    ∃ B : GL (Fin 2) F, (B : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧ ∀ g i j,
      ((B * r g * B⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j ∈ E ∧
      ‖((B * r g * B⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j‖ ≤ 1 := by sorry
