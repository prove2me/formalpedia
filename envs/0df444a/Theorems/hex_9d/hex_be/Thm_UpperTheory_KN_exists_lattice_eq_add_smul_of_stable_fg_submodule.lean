-- Prove2me | Theorems.hex_9d.hex_be.Thm_UpperTheory_KN_exists_lattice_eq_add_smul_of_stable_fg_submodule
-- name    : UpperTheory.KN.exists_lattice_eq_add_smul_of_stable_fg_submodule
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:18:27.421082+00:00
-- url     : https://prove2.me/theorems/9dbed971-cf79-5685-932c-f4f319319bb1
-- title:
--   KN: exists lattice eq add smul of stable fg submodule
-- statement:
--   The KN construction uses the exists lattice eq add smul of stable fg submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/ExistsLatticeEqAddSmulOfStableFgSubmodule.lean#L5-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/ExistsLatticeEqAddSmulOfStableFgSubmodule.lean#L5-L43

import Mathlib
import Definitions.hex_53.hex_01.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_HasPres
import Definitions.hex_19.hex_ae.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsLatticeEqAddSmulOfStableFgSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations TensorProduct UpperTheory.KN

theorem UpperTheory.KN.exists_lattice_eq_add_smul_of_stable_fg_submodule :
    ∀ {G O LL V : Type} [Group G] [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Field LL] [Algebra O LL] [IsFractionRing O LL]
      [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V] (ρ : Representation LL G V)
      (Λ : Lattice (O := O) ρ) (A : Submodule O V), A.FG → (∀ g, ∀ a ∈ A, ρ g a ∈ A) → ∀ μ : O, μ ≠ 0 →
      ∃ L : Lattice (O := O) ρ, ∀ v, v ∈ L.T ↔ ∃ a ∈ A, ∃ u ∈ Λ.T, v = a + μ • u := by sorry
