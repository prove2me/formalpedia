-- Prove2me | Theorems.hex_72.hex_98.Thm_GlobalTheory_T_kernelOfLineBundle_finiteFlat_subgroupScheme
-- name    : GlobalTheory.T.kernelOfLineBundle_finiteFlat_subgroupScheme
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T09:18:13.290841+00:00
-- url     : https://prove2.me/theorems/7298706d-3879-5f44-afbc-6421187dc317
-- title:
--   T: kernel Of Line Bundle finite Flat subgroup Scheme
-- statement:
--   The T construction uses the kernel Of Line Bundle finite Flat subgroup Scheme property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelOfLineBundleFiniteFlatSubgroupSchemeStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelOfLineBundleFiniteFlatSubgroupSchemeStatement.lean#L10-L11

import Mathlib
import Definitions.hex_60.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelOfLineBundleFiniteFlatSubgroupScheme
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_86.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelOfLineBundleFiniteFlatSubgroupSchemeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kernelOfLineBundle_finiteFlat_subgroupScheme : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (A : Over (Sp R)) [GrpObj A], IsAbelianScheme A → ∀ (L : LB A.left), L.IsLB → Out.RelAmple A L → ∃ (H : Over (Sp R)) (_ : GrpObj H) (i : H ⟶ A), IsMonHom i ∧ Mono i ∧ IsFinite H.hom ∧ Flat H.hom ∧ ∀ (T : Over (Sp R)) (x : T ⟶ A), GlobalTheory.MemKL A L x ↔ ∃ z : T ⟶ H, z ≫ i = x := by sorry
