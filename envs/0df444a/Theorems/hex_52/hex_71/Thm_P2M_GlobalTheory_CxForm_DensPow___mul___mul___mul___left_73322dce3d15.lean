-- Prove2me | Theorems.hex_52.hex_71.Thm_P2M_GlobalTheory_CxForm_DensPow___mul___mul___mul___left_73322dce3d15
-- name    : P2M_GlobalTheory_CxForm_DensPow___mul___mul___mul___left_73322dce3d15
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T19:18:57.087729+00:00
-- url     : https://prove2.me/theorems/52713750-82a2-5b1a-8e5a-6c0c873e8679
-- title:
--   P2 M Global Theory Cx Form Dens Pow   mul   mul   mul   left 73322dce3d15: P2 M Global Theory Cx Form Dens Pow   mul   mul   mul   left 73322dce3d15
-- statement:
--   The P2 M Global Theory Cx Form Dens Pow   mul   mul   mul   left 73322dce3d15 construction uses the P2 M Global Theory Cx Form Dens Pow   mul   mul   mul   left 73322dce3d15 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopPowerHermitianFormDensity.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopPowerHermitianFormDensity.lean#L13-L20

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_c1.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopPowerHermitianFormDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CxForm
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.DensPow
variable {n : ℕ}

theorem P2M_GlobalTheory_CxForm_DensPow___mul___mul___mul___left_73322dce3d15 (u w w' : Fin n ⊕ Fin n → ℂ) :
    ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ w * (ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ w') = (0 : Alt n) := by sorry

alias «GlobalTheory».«CxForm».«DensPow».«ι_mul_ι_mul_ι_mul_ι_left» := P2M_GlobalTheory_CxForm_DensPow___mul___mul___mul___left_73322dce3d15
