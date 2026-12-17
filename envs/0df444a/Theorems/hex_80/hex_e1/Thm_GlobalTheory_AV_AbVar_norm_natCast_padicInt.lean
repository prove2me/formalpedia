-- Prove2me | Theorems.hex_80.hex_e1.Thm_GlobalTheory_AV_AbVar_norm_natCast_padicInt
-- name    : GlobalTheory.AV.AbVar.norm_natCast_padicInt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:10:10.631482+00:00
-- url     : https://prove2.me/theorems/80e14f73-52f7-52a1-acfa-b180426da825
-- title:
--   Ab Var: norm nat Cast padic Int
-- statement:
--   The Ab Var construction uses the norm nat Cast padic Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicNormDegreeEqPadicNormDetTateModule.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicNormDegreeEqPadicNormDetTateModule.lean#L16-L24

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_15.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDetEqInvCardCokerStatement
import Definitions.hex_56.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleMapInjectiveCardCokerOfIsogenyStatement
import Definitions.hex_91.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteIffTateModuleMapInjectiveAndIsogenyIffStatement
import Definitions.hex_de.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleFreeFinrankTwoMulDim
import Definitions.hex_72.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyFlatFinrank
import Definitions.hex_dc.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicNormDegreeEqPadicNormDetTateModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar

theorem GlobalTheory.AV.AbVar.norm_natCast_padicInt (l : ℕ) [Fact l.Prime] {n : ℕ} (hn : n ≠ 0) :
    ‖((n : ℕ) : ℤ_[l])‖ = (l : ℝ) ^ (-(padicValNat l n : ℤ)) := by sorry
