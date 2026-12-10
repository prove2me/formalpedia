-- Prove2me | Theorems.hex_69.hex_ef.Thm_GlobalTheory_PtExt_prim_dlog_ne_zero
-- name    : GlobalTheory.PtExt.prim_dlog_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T09:12:19.613175+00:00
-- url     : https://prove2.me/theorems/69ef2810-446f-5fd0-bf6c-f3a1f5eedc16
-- title:
--   Pt Ext: prim dlog ne zero
-- statement:
--   The Pt Ext construction uses the prim dlog ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsDatNeZero.lean#L247-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsDatNeZero.lean#L247-L249

import Mathlib
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_23.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormPrimNeZero
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Theorems.hex_15.hex_6a.Thm_GlobalTheory_DeRham_MultGrp_cl_dlog_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PtExt
variable {R : Type} [CommRing R]
variable {A : Over (Sp R)} [GrpObj A] {p : ℕ} {G : PDivGroup p R}
variable {t : G.TorsionTower A} {c : primDR A} (d : Dat t c)

theorem GlobalTheory.PtExt.prim_dlog_ne_zero [Nontrivial R] :
    (⟨_, MultGrp.cl_dlog_mem (R := R)⟩ : primDR (ReciprocityTheory.ChartRestriction.G.Semi.Gm (Sp R))) ≠ 0 := by sorry
