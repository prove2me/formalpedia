-- Prove2me | Theorems.hex_71.hex_e9.Thm_GlobalTheory_PsCo_Pc1_A_coefM_pencil
-- name    : GlobalTheory.PsCo.Pc1.A.coefM_pencil
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:36:46.033819+00:00
-- url     : https://prove2.me/theorems/71e9654c-2a33-559c-837d-290089e98ebd
-- title:
--   A: coef M pencil
-- statement:
--   The A construction uses the coef M pencil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MuPowLambdaProductCoeffMuVariablePencilEmbedding.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MuPowLambdaProductCoeffMuVariablePencilEmbedding.lean#L37-L41

import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_51.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PscoTCore
import Definitions.hex_77.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TDualProd
import Definitions.hex_20.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BarMSingle
import Definitions.hex_93.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DMBlockEntries
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DMDetbPEqZero
import Definitions.hex_38.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LambdaCoeffCommutesModeDerivation
import Definitions.hex_42.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LambdaMonomialCoeffDualNumberProductEq
import Definitions.hex_3a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DMuEqExtDerivation
import Definitions.hex_a2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuCoeffPartialDerivMuEqSuccMul
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefMPencil
import Mathlib
import Definitions.hex_2a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuPowLambdaProductCoeffMuVariablePencilEmbedding
import Theorems.hex_8b.hex_d8.Thm_GlobalTheory_coefM_pencil

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A

theorem GlobalTheory.PsCo.Pc1.A.coefM_pencil : ∀ {n L : ℕ} {I : Type} [Fintype I] [DecidableEq I] (A0 B0 : Matrix I I (PolyL n L)),
    let Z : Matrix I I (PolyM n L) := fun x y => muM n L * inM n L (A0 x y) + inM n L (B0 x y)
    (∀ k, Fintype.card I < k → coefM n L k Z.det = 0) ∧ coefM n L (Fintype.card I) Z.det = A0.det ∧
      ∀ k x y, Fintype.card I ≤ k → coefM n L k (Z.adjugate y x) = 0 := by sorry
