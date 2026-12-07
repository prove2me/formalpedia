-- Prove2me | Theorems.hex_6f.hex_53.Thm_P2M_GlobalTheory_CxForm_HolAtlas_dens_sub__b7eb1c4a362e
-- name    : P2M_GlobalTheory_CxForm_HolAtlas_dens_sub__b7eb1c4a362e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:23:09.144838+00:00
-- url     : https://prove2.me/theorems/6f53d012-8e3e-5ff5-9457-2f58b5af6b68
-- title:
--   P2 M Global Theory Cx Form Hol Atlas dens sub  b7eb1c4a362e: P2 M Global Theory Cx Form Hol Atlas dens sub  b7eb1c4a362e
-- statement:
--   The P2 M Global Theory Cx Form Hol Atlas dens sub  b7eb1c4a362e construction uses the P2 M Global Theory Cx Form Hol Atlas dens sub  b7eb1c4a362e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSubOfIsForm.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSubOfIsForm.lean#L27-L28

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_b0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GluedChartDensityMeasureAddOfCompatibleOn
import Definitions.hex_19.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDensityPullbackEqNormSqDetMulStatement
import Definitions.hex_b9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueMeasUnivNeTopOfCompactStatement
import Definitions.hex_8e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSubOfIsForm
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
open Set Matrix MeasureTheory
open GlobalTheory.HermFrame
open scoped ComplexOrder ENNReal
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.HolAtlas
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)

theorem P2M_GlobalTheory_CxForm_HolAtlas_dens_sub__b7eb1c4a362e (x y : Alt n) : dens (x - y) = dens x - dens y := by sorry

alias «GlobalTheory».«CxForm».«HolAtlas».«dens_sub'» := P2M_GlobalTheory_CxForm_HolAtlas_dens_sub__b7eb1c4a362e
