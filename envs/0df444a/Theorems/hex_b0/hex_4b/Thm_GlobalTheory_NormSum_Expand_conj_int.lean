-- Prove2me | Theorems.hex_b0.hex_4b.Thm_GlobalTheory_NormSum_Expand_conj_int
-- name    : GlobalTheory.NormSum.Expand.conj_int
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:00:34.843174+00:00
-- url     : https://prove2.me/theorems/b04b1859-2e07-5b97-86a4-7c89b0091bcb
-- title:
--   Expand: conj int
-- statement:
--   The Expand construction uses the conj int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DefiniteThetaPairTestVectorExpansion.lean#L106-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DefiniteThetaPairTestVectorExpansion.lean#L106-L143

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_2f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPointStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_43.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOneStatement
import Definitions.hex_64.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTestVectorExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Expand
variable {D : D7}

theorem GlobalTheory.NormSum.Expand.conj_int {R : Type} [CommRing R] (O : Subring R) {N N' : ℕ} (g : GL (Fin N) R) (g' : GL (Fin N') R)
    (S A w : Matrix (Fin N') (Fin N) R) (M n n' : ℕ)
    (h : ∀ i j, (n : R) * (g : Matrix (Fin N) (Fin N) R) i j ∈ O)
    (h' : ∀ i j, (n' : R) * ((g'⁻¹ : GL (Fin N') R) : Matrix (Fin N') (Fin N') R) i j ∈ O)
    (hS : ∀ i j, S i j ∈ O) (hw : ∀ i j, w i j ∈ O)
    (he : ∀ i j, A i j - ((g' : Matrix (Fin N') (Fin N') R) * S *
      ((g⁻¹ : GL (Fin N) R) : Matrix (Fin N) (Fin N) R)) i j = ((M * (n' * n) : ℕ) : R) * w i j)
    (x : Fin N → R) (hx : ∀ i, ((g⁻¹ : GL (Fin N) R) : Matrix (Fin N) (Fin N) R).mulVec x i ∈ O) :
    ∀ i, ((g'⁻¹ : GL (Fin N') R) : Matrix (Fin N') (Fin N') R).mulVec (A.mulVec x) i ∈ O := by sorry
