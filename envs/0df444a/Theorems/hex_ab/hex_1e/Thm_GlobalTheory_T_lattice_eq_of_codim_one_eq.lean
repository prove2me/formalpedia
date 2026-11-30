-- Prove2me | Theorems.hex_ab.hex_1e.Thm_GlobalTheory_T_lattice_eq_of_codim_one_eq
-- name    : GlobalTheory.T.lattice_eq_of_codim_one_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:33:53.88419+00:00
-- url     : https://prove2.me/theorems/ab1ea9a8-0784-4b32-8aab-ecc538173588
-- title:
--   T: lattice eq of codim one eq
-- statement:
--   The T construction uses the lattice eq of codim one eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeEqOfCodimOneEqStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeEqOfCodimOneEqStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f0.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEqOfCodimOneEq
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_27.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEqOfCodimOneEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lattice_eq_of_codim_one_eq : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) [IsLocallyNoetherian X], IsCptGen ξ → ∀ (T : Set (Cpt ξ)), (∀ p ∈ T, ∀ q : Cpt ξ, q.1 ⤳ p.1 → q ∈ T) → (∀ p ∈ T, IsIntegrallyClosed (X.presheaf.stalk p.1)) → ∀ (E : Type) [AddCommGroup E] [Module Ω E] (L L' : Lat ξ E) (r : ℕ) (V : Submodule Ω E), L.IsVBOn T r V → L'.IsVBOn T r V → (∀ p ∈ T, ringKrullDim (X.presheaf.stalk p.1) = 1 → L p = L' p) → ∀ p ∈ T, L p = L' p := by sorry
