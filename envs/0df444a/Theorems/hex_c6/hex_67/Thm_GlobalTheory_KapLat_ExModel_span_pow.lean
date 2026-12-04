-- Prove2me | Theorems.hex_c6.hex_67.Thm_GlobalTheory_KapLat_ExModel_span_pow
-- name    : GlobalTheory.KapLat.ExModel.span_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:03:10.044384+00:00
-- url     : https://prove2.me/theorems/c667e05f-02f2-5230-9479-66716653adc2
-- title:
--   Ex Model: span pow
-- statement:
--   The Ex Model construction uses the span pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHermitianMultiplicationModelNonsplit.lean#L92-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHermitianMultiplicationModelNonsplit.lean#L92-L98

import Mathlib
import Definitions.hex_31.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjRelEquiv
import Definitions.hex_68.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeftMulMatrixTransfer
import Definitions.hex_e7.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReducedFreeAlgebraTraceFormPerfect
import Definitions.hex_a5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianMultiplicationModelNonsplit
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat
open scoped Classical
open GlobalTheory GlobalTheory.KapLat GlobalTheory.KapLat.ExModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {K : GlobalTheory.UnitLemma.UQ} {B : GlobalTheory.UnitLemma.InvAlg K} {n : ℕ}
variable {u : B.A} {Q' : K.E[X]}

theorem GlobalTheory.KapLat.ExModel.span_pow (hQm : Q'.Monic) (hdeg : Q'.natDegree = n)
    (hadj : Algebra.adjoin K.E {u} = ⊤) (hroot : aeval u Q' = 0) :
    ⊤ ≤ Submodule.span K.E (Set.range fun i : Fin n => u ^ (i : ℕ)) := by sorry
