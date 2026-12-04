-- Prove2me | Theorems.hex_a1.hex_d5.Thm_P2M_GlobalTheory_WeilReal_QuadAlg_pderiv_comm__cc6ce2902037
-- name    : P2M_GlobalTheory_WeilReal_QuadAlg_pderiv_comm__cc6ce2902037
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:57:06.08032+00:00
-- url     : https://prove2.me/theorems/a1d58896-03ba-517f-86ae-1c44f740da1a
-- title:
--   P2 M Global Theory Weil Real Quad Alg pderiv comm  cc6ce2902037: P2 M Global Theory Weil Real Quad Alg pderiv comm  cc6ce2902037
-- statement:
--   The P2 M Global Theory Weil Real Quad Alg pderiv comm  cc6ce2902037 construction uses the P2 M Global Theory Weil Real Quad Alg pderiv comm  cc6ce2902037 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PderivComm.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PderivComm.lean#L14-L23

import Mathlib
import Definitions.hex_f1.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilFull
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RaisingLoweringOperators
import Definitions.hex_28.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PderivComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeilReal GlobalTheory.WeilReal.QuadAlg
open Matrix MvPolynomial
open scoped ComplexConjugate

theorem P2M_GlobalTheory_WeilReal_QuadAlg_pderiv_comm__cc6ce2902037 {σ : Type} (i j : σ) (p : MvPolynomial σ ℂ) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by sorry

alias «GlobalTheory».«WeilReal».«QuadAlg».«pderiv_comm'» := P2M_GlobalTheory_WeilReal_QuadAlg_pderiv_comm__cc6ce2902037
