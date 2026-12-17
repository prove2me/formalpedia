-- Prove2me | Theorems.hex_ca.hex_80.Thm_UpperTheory_triangular_basis_from_unit_minors
-- name    : UpperTheory.triangular_basis_from_unit_minors
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:31:39.928998+00:00
-- url     : https://prove2.me/theorems/ca809df1-9609-5e32-b14d-e7cc84f1c2be
-- title:
--   Upper Theory: triangular basis from unit minors
-- statement:
--   The Upper Theory construction uses the triangular basis from unit minors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/TriangularBasisFromUnitMinors.lean#L36-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/TriangularBasisFromUnitMinors.lean#L36-L57

import Mathlib
import Definitions.hex_0d.hex_67.Def_Development_AutomorphicArithmetic_LocalEmbeddings_TriFrDefs
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentSectionsOnNormalModel
import Definitions.hex_36.hex_00.Def_Development_AutomorphicArithmetic_DivisorFrames_TriangularBasisFromUnitMinors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.LineNorm GlobalTheory.Mean4O
attribute [local instance] Over.cartesianMonoidalCategory

theorem UpperTheory.triangular_basis_from_unit_minors :
    ∀ (A K : Type) [CommRing A] [CommRing K] (ι : A →+* K), Function.Injective ι → ∀ (n g : ℕ) (a : Fin n → Fin g → K), (∀ (k : ℕ) (hk : k ≤ n) (s : Fin k → Fin g), ∃ c : A, ι c = minor a hk s) → (∀ (k : ℕ) (hk : k ≤ n), ∃ (s : Fin k → Fin g) (c : Aˣ), ι c = minor a hk s) → ∃ (v : Fin n → Fin g → A) (T : Fin n → Fin n → K), (∀ i, T i i = 1) ∧ (∀ i l, i < l → T i l = 0) ∧ (∀ i, (fun j => ι (v i j)) = ∑ l, T i l • a l) ∧ ∃ s, IsUnit (minor v le_rfl s) := by sorry
