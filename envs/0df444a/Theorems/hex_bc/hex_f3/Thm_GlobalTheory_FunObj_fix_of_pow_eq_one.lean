-- Prove2me | Theorems.hex_bc.hex_f3.Thm_GlobalTheory_FunObj_fix_of_pow_eq_one
-- name    : GlobalTheory.FunObj.fix_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:03:43.10729+00:00
-- url     : https://prove2.me/theorems/bcf30884-d54a-51c2-8cc7-8675c8409e27
-- title:
--   Fun Obj: fix of pow eq one
-- statement:
--   The Fun Obj construction uses the fix of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOneOfConjMemOfPow.lean#L16-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOneOfConjMemOfPow.lean#L16-L48

import Mathlib
import Definitions.hex_c3.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GridTestLatticeLargestSlopeBound
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
import Definitions.hex_6e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfConjMemOfPow
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV Formalism.UG
open GlobalTheory.ChiGrid
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.FunObj.fix_of_pow_eq_one {R V : Type} [CommRing R] [IsDomain R] [AddCommGroup V] [Module R V] [Module.IsTorsionFree R V]
    {M : Submodule R V} (hM : M.FG) {𝔭 : Ideal R} (h𝔭 : 𝔭.IsMaximal) {δ : Module.End R V}
    (hδ : ∀ x ∈ M, δ x - x ∈ 𝔭 • M) {m : ℕ} (hm : (m : R) ∉ 𝔭) (h1 : δ ^ m = 1) : ∀ x ∈ M, δ x = x := by sorry
