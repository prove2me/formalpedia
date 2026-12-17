-- Prove2me | Theorems.hex_92.hex_62.Thm_GlobalTheory_T_mem_hodgeFiltration_of_orthogonal_perfectPairing
-- name    : GlobalTheory.T.mem_hodgeFiltration_of_orthogonal_perfectPairing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:33:57.08517+00:00
-- url     : https://prove2.me/theorems/9262d21f-b318-5f17-a113-5f5b69ede2c6
-- title:
--   T: mem hodge Filtration of orthogonal perfect Pairing
-- statement:
--   The T construction uses the mem hodge Filtration of orthogonal perfect Pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemHodgeFiltrationOfOrthogonalPerfectPairingStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemHodgeFiltrationOfOrthogonalPerfectPairingStatement.lean#L13-L14

import Mathlib
import Definitions.hex_ee.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHodgeFiltrationOfOrthogonalPerfectPairing
import Definitions.hex_82.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PtAlgSpOver
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_48.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHodgeFiltrationOfOrthogonalPerfectPairingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_hodgeFiltration_of_orthogonal_perfectPairing : GlobalTheory.Published.AbelianHodgeDeRham → ∀ (R : Type) [CommRing R] [Nontrivial R] (A B : Over (Sp R)) [GrpObj A] [GrpObj B] (g : ℕ), IsAbelianScheme A → IsAbelianScheme B → SmoothOfRelativeDimension g A.hom → SmoothOfRelativeDimension g B.hom → ∀ P : LB (A ⊗ B).left, AbDual.IsPerfect A B P → ∀ φ : HdR A →ₗ[R] HdR B →ₗ[R] R, AbDual.IsCorrForm (dp0 R) (𝟙 _) A B P φ → ∀ y : HdR B, (∀ x ∈ Fil A, φ x y = 0) → y ∈ Fil B := by sorry
