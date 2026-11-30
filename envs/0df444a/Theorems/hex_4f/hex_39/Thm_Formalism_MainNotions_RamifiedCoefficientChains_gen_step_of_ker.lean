-- Prove2me | Theorems.hex_4f.hex_39.Thm_Formalism_MainNotions_RamifiedCoefficientChains_gen_step_of_ker
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.gen_step_of_ker
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:36:41.69749+00:00
-- url     : https://prove2.me/theorems/4f39e969-9828-5c41-86ae-6b7c76cc3dbc
-- title:
--   Ramified Coefficient Chains: gen step of ker
-- statement:
--   The Ramified Coefficient Chains construction uses the gen step of ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeFiniteCohomologyGeneratorBound.lean#L51-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeFiniteCohomologyGeneratorBound.lean#L51-L80

import Mathlib
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_61.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoryWindows
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {O : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
  {Q : Type} [AddCommGroup Q] [Module O Q]
variable {M : Type} [AddCommGroup M] [Module O M]

theorem Formalism.MainNotions.RamifiedCoefficientChains.gen_step_of_ker (A B : Submodule O M) (ob : ↥B →ₗ[O] Q)
    (hker : ∀ x : ↥B, ob x = 0 ↔ (x : M) ∈ A) (m : ℕ) (s : Finset Q) (hs : s.card ≤ m)
    (hQ : Submodule.span O (↑s : Set Q) = ⊤) :
    ∃ t : Finset M, t.card ≤ m ∧ (↑t : Set M) ⊆ B ∧ B ≤ Submodule.span O (↑t : Set M) ⊔ A := by sorry
