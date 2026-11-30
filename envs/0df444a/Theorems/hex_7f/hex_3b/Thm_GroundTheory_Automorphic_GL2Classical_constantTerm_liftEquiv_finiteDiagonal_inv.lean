-- Prove2me | Theorems.hex_7f.hex_3b.Thm_GroundTheory_Automorphic_GL2Classical_constantTerm_liftEquiv_finiteDiagonal_inv
-- name    : GroundTheory.Automorphic.GL2Classical.constantTerm_liftEquiv_finiteDiagonal_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:42:50.559728+00:00
-- url     : https://prove2.me/theorems/7f3b1167-0c73-54e5-ad34-60e96aee3292
-- title:
--   GL2 Classical: constant Term lift Equiv finite Diagonal inv
-- statement:
--   The GL2 Classical construction uses the constant Term lift Equiv finite Diagonal inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/CuspConverse.lean#L89-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/CuspConverse.lean#L89-L154

import Mathlib
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
import Definitions.hex_93.hex_58.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspConverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global ModularForm
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.constantTerm_liftEquiv_finiteDiagonal_inv
    (f : SlashInvariantForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) (δ : GL (Fin 2) ℚ)
    (hδ : 0 < (δ.det.val : ℚ)) :
    ∃ M : ℕ, 0 < M ∧ (∀ z : ℍ, ((f : ℍ → ℂ) ∣[k] toReal δ) ((M : ℝ) +ᵥ z) = ((f : ℍ → ℂ) ∣[k] toReal δ) z) ∧
      ∀ z : ℍ, ∃ c : ℂ, c ≠ 0 ∧
        constantTerm 1 (liftEquiv N k f : AdelicGL ℚ 2 → ℂ)
            (realEmb (borelGL z) * finEmb ℚ 2 (finiteDiagonal ℚ 2 δ⁻¹)) =
          c * ∫ t in (0 : ℝ)..M, ((f : ℍ → ℂ) ∣[k] toReal δ) (t +ᵥ z) := by sorry
