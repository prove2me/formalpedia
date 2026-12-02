-- Prove2me | Theorems.hex_bc.hex_ca.Thm_UpperTheory_V_AlgebraTools_regCosetFour
-- name    : UpperTheory.V.AlgebraTools.regCosetFour
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:28:22.710768+00:00
-- url     : https://prove2.me/theorems/bccaa588-85ce-506d-842a-0c309e87369e
-- title:
--   Algebra Tools: reg Coset Four
-- statement:
--   The Algebra Tools construction uses the reg Coset Four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/MonomialRepresentations/RegCosetFour.lean#L337-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/MonomialRepresentations/RegCosetFour.lean#L337-L394

import Mathlib
import Definitions.hex_ed.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_IdCompMat
import Definitions.hex_79.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_AdjugateCornerEqMinor
import Definitions.hex_c2.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_DiscSwap
import Definitions.hex_d7.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_RelWeight
import Definitions.hex_00.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_TorusTransfer
import Definitions.hex_b1.hex_76.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Diagz
import Definitions.hex_d4.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_RegCosetFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix

theorem UpperTheory.V.AlgebraTools.regCosetFour :
    ∀ (K G : Type) [Field K] [IsAlgClosed K] [Group G] [TopologicalSpace G] [IsTopologicalGroup G], (2 : K) ≠ 0 →
      ∀ (r : G →* Matrix (Fin 4) (Fin 4) K),
      (∀ f : MvPolynomial (Fin 4 × Fin 4) K, IsClosed {g | MvPolynomial.eval (fun p => r g p.1 p.2) f = 0}) →
      Submodule.span K (Set.range r) = ⊤ →
      (∃ (u : G) (a : Fin 4 → Kˣ), (r u).charpoly = ∏ i, (X - C (a i : K)) ∧ ∀ i j, i ≠ j → ¬ IsOfFinOrder (a i / a j)) →
      (∀ N : Subgroup G, IsOpen (N : Set G) → N.Normal → N.FiniteIndex → ∃ g ∈ N, ∃ h ∈ N, r g * r h ≠ r h * r g) →
      ∀ U : Subgroup G, U.FiniteIndex → ∀ σ : G, ∃ g ∈ U, (r (σ * g)).charpoly.Separable := by sorry
