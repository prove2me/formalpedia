-- Prove2me | Theorems.hex_8d.hex_fc.Thm_GlobalTheory_Ex_Arch_int_eq_of_exp_div_eq
-- name    : GlobalTheory.Ex.Arch.int_eq_of_exp_div_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:11:13.028885+00:00
-- url     : https://prove2.me/theorems/8dfc2b63-aae8-568d-ac49-849d5737ee2a
-- title:
--   Arch: int eq of exp div eq
-- statement:
--   The Arch construction uses the int eq of exp div eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ObjStOfTripleReframe.lean#L15-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ObjStOfTripleReframe.lean#L15-L32

import Mathlib
import Definitions.hex_8e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ReframeSt
import Definitions.hex_fb.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsOfDouble
import Definitions.hex_df.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLatticeUniformisationOfPrimTheta
import Definitions.hex_3c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_AppellHumbertDataOfIsoCube
import Definitions.hex_c0.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ObjStOfTripleReframe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Arch
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Arch

theorem GlobalTheory.Ex.Arch.int_eq_of_exp_div_eq {m n : ℤ} (h : ∀ k : ℕ, 0 < k →
    Complex.exp (-(2 * Real.pi * Complex.I) * (m : ℂ) / k) = Complex.exp (-(2 * Real.pi * Complex.I) * (n : ℂ) / k)) :
    m = n := by sorry
