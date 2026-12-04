-- Prove2me | Theorems.hex_cf.hex_aa.Thm_GlobalTheory_T_esymm_mul_schurPolynomialJacobiTrudi
-- name    : GlobalTheory.T.esymm_mul_schurPolynomialJacobiTrudi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:38:48.868479+00:00
-- url     : https://prove2.me/theorems/cfaa7be9-9490-58fb-9f4b-aa098bc4a722
-- title:
--   T: esymm mul schur Polynomial Jacobi Trudi
-- statement:
--   The T construction uses the esymm mul schur Polynomial Jacobi Trudi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EsymmMulSchurPolynomialJacobiTrudiStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EsymmMulSchurPolynomialJacobiTrudiStatement.lean#L6-L7

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EsymmMulSchurPolynomialJacobiTrudi
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_60.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EsymmMulSchurPolynomialJacobiTrudiStatement
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.esymm_mul_schurPolynomialJacobiTrudi : ∀ (n : ℕ) (l : Fin n → ℕ), Antitone l → ∀ j ≤ n, MvPolynomial.esymm (Fin n) ℤ j * GlobalTheory.JSW.schur n l = ∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun J => J.card = j ∧ Antitone (l + (fun i => if i ∈ J then 1 else 0))), GlobalTheory.JSW.schur n (l + (fun i => if i ∈ J then 1 else 0)) := by sorry
