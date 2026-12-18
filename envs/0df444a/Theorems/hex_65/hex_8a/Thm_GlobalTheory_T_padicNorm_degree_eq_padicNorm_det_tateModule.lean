-- Prove2me | Theorems.hex_65.hex_8a.Thm_GlobalTheory_T_padicNorm_degree_eq_padicNorm_det_tateModule
-- name    : GlobalTheory.T.padicNorm_degree_eq_padicNorm_det_tateModule
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:23:19.696055+00:00
-- url     : https://prove2.me/theorems/658a7db6-cf2e-5904-a034-ce84ebc3a095
-- title:
--   T: padic Norm degree eq padic Norm det tate Module
-- statement:
--   The T construction uses the padic Norm degree eq padic Norm det tate Module property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicNormDegreeEqPadicNormDetTateModuleStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicNormDegreeEqPadicNormDetTateModuleStatement.lean#L10-L11

import Mathlib
import Definitions.hex_dc.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicNormDegreeEqPadicNormDetTateModule
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_87.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicNormDegreeEqPadicNormDetTateModuleStatement
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.padicNorm_degree_eq_padicNorm_det_tateModule : ∀ (K : Type) [Field K] (l : ℕ) [Fact l.Prime], (l : K) ≠ 0 → ∀ (A : AbVar K) (f : End A), ‖((deg (A := A) (B := A) f : ℕ) : ℤ_[l])‖ = ‖LinearMap.det (tend l A f)‖ := by sorry
