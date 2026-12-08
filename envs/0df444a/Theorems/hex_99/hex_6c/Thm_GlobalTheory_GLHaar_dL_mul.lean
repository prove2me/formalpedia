-- Prove2me | Theorems.hex_99.hex_6c.Thm_GlobalTheory_GLHaar_dL_mul
-- name    : GlobalTheory.GLHaar.dL_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T00:44:48.103478+00:00
-- url     : https://prove2.me/theorems/996c6ab9-2780-59f2-9ecb-0c92e033aff7
-- title:
--   GLHaar: d L mul
-- statement:
--   The GLHaar construction uses the d L mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHaarGLRealPointsDensityDetInv.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHaarGLRealPointsDensityDetInv.lean#L27-L30

import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlRes
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsExpLieAlgebraComplexUnits
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarGLRealPointsDensityDetInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.HCA GroundTheory.Automorphic
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.GLHaar
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.GLHaar.dL_mul (y x : Lie E a) : dL (lmul y x) = dL y * dL x := by sorry
