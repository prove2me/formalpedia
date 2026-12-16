-- Prove2me | Theorems.hex_a9.hex_7b.Thm_P2M_GlobalTheory_T_isReg_of_periodic_of_isReg_sub__61afee1d9f56
-- name    : P2M_GlobalTheory_T_isReg_of_periodic_of_isReg_sub__61afee1d9f56
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:48:13.103475+00:00
-- url     : https://prove2.me/theorems/a97bf8d8-db34-57dd-9d0c-2a57aef5d620
-- title:
--   P2 M Global Theory T is Reg of periodic of is Reg sub  61afee1d9f56: P2 M Global Theory T is Reg of periodic of is Reg sub  61afee1d9f56
-- statement:
--   The P2 M Global Theory T is Reg of periodic of is Reg sub  61afee1d9f56 construction uses the P2 M Global Theory T is Reg of periodic of is Reg sub  61afee1d9f56 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegOfPeriodicOfIsRegSubStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegOfPeriodicOfIsRegSubStatement.lean#L8-L9

import Mathlib
import Definitions.hex_60.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegOfPeriodicOfIsRegSub
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_8c.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegOfPeriodicOfIsRegSubStatement
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isReg_of_periodic_of_isReg_sub__61afee1d9f56 : ∀ (A : Over (Sp ℂ)) [GrpObj A] (g : ℕ) (L : LB A.left) (u : HolUnif A L g), IsAbelianScheme A → ∀ (K : Type) (W : K → A.left.Opens) (h : K → (Fin g → ℂ) → ℂ), ⨆ i, W i = ⊤ → (∀ i, DifferentiableOn ℂ (h i) (pre u.ex (W i))) → (∀ i (l : u.Λ), ∀ z ∈ pre u.ex (W i), h i (z + l) = h i z) → (∀ i j, IsReg u.ex (W i ⊓ W j) (h i - h j)) → ∀ i, IsReg u.ex (W i) (h i) := by sorry

alias «GlobalTheory».«T».«isReg_of_periodic_of_isReg_sub'» := P2M_GlobalTheory_T_isReg_of_periodic_of_isReg_sub__61afee1d9f56
