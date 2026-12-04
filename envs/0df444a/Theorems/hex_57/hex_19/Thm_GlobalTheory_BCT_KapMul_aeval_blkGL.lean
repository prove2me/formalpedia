-- Prove2me | Theorems.hex_57.hex_19.Thm_GlobalTheory_BCT_KapMul_aeval_blkGL
-- name    : GlobalTheory.BCT.KapMul.aeval_blkGL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:04:41.882845+00:00
-- url     : https://prove2.me/theorems/57199cd0-ea12-55c1-a434-021936c8596c
-- title:
--   Kap Mul: aeval blk GL
-- statement:
--   The Kap Mul construction uses the aeval blk GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaConstantMulOfCoprimeEllipticPolynomials.lean#L233-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaConstantMulOfCoprimeEllipticPolynomials.lean#L233-L235

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.KapMul
variable {R : Type} [CommRing R] {n a b : ℕ}
variable (h : Matrix (Fin n) (Fin a ⊕ Fin b) R) (h' : Matrix (Fin a ⊕ Fin b) (Fin n) R) (h1 : h * h' = 1)
    (h2 : h' * h = 1)

theorem GlobalTheory.BCT.KapMul.aeval_blkGL (x : GL (Fin a) R) (y : GL (Fin b) R) (f : R[X]) :
    aeval (blkGL h h' h1 h2 (x, y)).val f = blkHom h h' h1 h2 (aeval x.val f, aeval y.val f) := by sorry
