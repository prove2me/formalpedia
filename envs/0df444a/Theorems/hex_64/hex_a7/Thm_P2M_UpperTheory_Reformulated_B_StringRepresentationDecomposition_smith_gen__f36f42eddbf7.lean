-- Prove2me | Theorems.hex_64.hex_a7.Thm_P2M_UpperTheory_Reformulated_B_StringRepresentationDecomposition_smith_gen__f36f42eddbf7
-- name    : P2M_UpperTheory_Reformulated_B_StringRepresentationDecomposition_smith_gen__f36f42eddbf7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:38:28.819469+00:00
-- url     : https://prove2.me/theorems/64a7b0cc-6519-5762-ac6f-7f6e615720f9
-- title:
--   P2 M Upper Theory Reformulated B String Representation Decomposition smith gen  f36f42eddbf7: P2 M Upper Theory Reformulated B String Representation Decomposition smith gen  f36f42eddbf7
-- statement:
--   The P2 M Upper Theory Reformulated B String Representation Decomposition smith gen  f36f42eddbf7 construction uses the P2 M Upper Theory Reformulated B String Representation Decomposition smith gen  f36f42eddbf7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/G6Decomposition.lean#L171-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/G6Decomposition.lean#L171-L190

import Mathlib
import Definitions.hex_b9.hex_00.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_G6Decomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_StringRepresentationDecomposition_smith_gen__f36f42eddbf7.{u_1} :
    ∀ {K : Type u_1} [inst : NormedField K] [IsUltrametricDist K] {n : ℕ} (P : GL (Fin n) K),
      ∃ (U : GL (Fin n) K) (V : GL (Fin n) K) (d : Fin n → K),
        (∀ (i j : Fin n), ‖(↑U : Matrix (Fin n) (Fin n) K) i j‖ ≤ (1 : ℝ)) ∧
          (∀ (i j : Fin n), ‖(↑U⁻¹ : Matrix (Fin n) (Fin n) K) i j‖ ≤ (1 : ℝ)) ∧
            (∀ (i j : Fin n), ‖(↑V : Matrix (Fin n) (Fin n) K) i j‖ ≤ (1 : ℝ)) ∧
              (∀ (i j : Fin n), ‖(↑V⁻¹ : Matrix (Fin n) (Fin n) K) i j‖ ≤ (1 : ℝ)) ∧
                (∀ (i : Fin n), d i ≠ (0 : K)) ∧
                  (↑P : Matrix (Fin n) (Fin n) K) =
                    (↑U : Matrix (Fin n) (Fin n) K) * Matrix.diagonal d * (↑V : Matrix (Fin n) (Fin n) K) := by sorry

alias «UpperTheory».«Reformulated».«B».«StringRepresentationDecomposition».«smith_gen».«» := P2M_UpperTheory_Reformulated_B_StringRepresentationDecomposition_smith_gen__f36f42eddbf7
