-- Prove2me | Theorems.hex_d1.hex_1d.Thm_GlobalTheory_T_abelianScheme_exists_comp_eq_nsmul_of_kernel_killed
-- name    : GlobalTheory.T.abelianScheme_exists_comp_eq_nsmul_of_kernel_killed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:37:25.485658+00:00
-- url     : https://prove2.me/theorems/d11d5730-bd07-5781-9a74-0bceb7a26d2e
-- title:
--   T: abelian Scheme exists comp eq nsmul of kernel killed
-- statement:
--   The T construction uses the abelian Scheme exists comp eq nsmul of kernel killed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeExistsCompEqNsmulOfKernelKilledStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeExistsCompEqNsmulOfKernelKilledStatement.lean#L9-L10

import Mathlib
import Definitions.hex_ab.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeExistsCompEqNsmulOfKernelKilled
import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_b7.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeExistsCompEqNsmulOfKernelKilledStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.abelianScheme_exists_comp_eq_nsmul_of_kernel_killed : ∀ (k : Type) [Field k] (A B : Over (Sp k)) [GrpObj A] [IsCommMonObj A] [GrpObj B] [IsCommMonObj B] (g : ℕ), IsAbelianScheme A → IsAbelianScheme B → SmoothOfRelativeDimension g A.hom → SmoothOfRelativeDimension g B.hom → ∀ (l : A ⟶ B), IsMonHom l → ∀ e : ℕ, IsUnit (e : k) → (∀ (T : Over (Sp k)) (x : T ⟶ A), x ≫ l = 1 → x ^ e = 1) → ∃ m : B ⟶ A, IsMonHom m ∧ l ≫ m = 𝟙 A ^ e := by sorry
