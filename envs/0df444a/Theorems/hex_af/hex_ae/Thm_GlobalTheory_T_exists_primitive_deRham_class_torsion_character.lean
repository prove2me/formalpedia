-- Prove2me | Theorems.hex_af.hex_ae.Thm_GlobalTheory_T_exists_primitive_deRham_class_torsion_character
-- name    : GlobalTheory.T.exists_primitive_deRham_class_torsion_character
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:37:00.820629+00:00
-- url     : https://prove2.me/theorems/afaebc6f-3a54-5064-a547-ea5664a640c2
-- title:
--   T: exists primitive de Rham class torsion character
-- statement:
--   The T construction uses the exists primitive de Rham class torsion character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimitiveDeRhamClassTorsionCharacterStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimitiveDeRhamClassTorsionCharacterStatement.lean#L14-L15

import Mathlib
import Definitions.hex_43.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveDeRhamClassTorsionCharacter
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsCharZero
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_a8.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveDeRhamClassTorsionCharacterStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem _root_.GlobalTheory.T.exists_primitive_deRham_class_torsion_character : ∀ (p : ℕ) [Fact p.Prime]  (R : Type) [CommRing R] (N : ℕ), (p : R) ^ N = 0 → ∀ (A : Over (Sp R)) [GrpObj A], IsAbelianScheme A → AllPrim (dp0 R) (𝟙 _) A → Function.Surjective (toH1O (A.hom ≫ 𝟙 _)) → ∀ (G : PDivGroup p R) (t : G.TorsionTower A) (b : Fn0 A), IsTorsChar (p ^ N) b → ∃ (c : primDR A) (d : Dat t c), ∀ (D : Type) [CommRing D] [Algebra R D] (x : Pt A D), x ^ (p ^ N) = 1 → chi (p ^ N) d.g D x = b D x := by sorry
