-- Prove2me | Theorems.hex_c5.hex_a0.Thm_GlobalTheory_PMon_ResR_phi_fix_of_res
-- name    : GlobalTheory.PMon.ResR.phi_fix_of_res
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:24:34.530822+00:00
-- url     : https://prove2.me/theorems/c5a0087d-fc16-5f24-9c32-54efa456a2d2
-- title:
--   Res R: phi fix of res
-- statement:
--   The Res R construction uses the phi fix of res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSpanRestrictionLatticeColumns.lean#L51-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSpanRestrictionLatticeColumns.lean#L51-L71

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_29.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDetResMat
import Definitions.hex_9d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRestrictionLatticeColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon GlobalTheory.PMon.ResR TensorProduct
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.ResR
open Matrix
variable {l : ℕ} [Fact l.Prime] {r : ℕ}
variable (P : LocPrime l) {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.PMon.ResR.phi_fix_of_res (hr : 0 < r) (ω : Fin r → ↥(MaximalUnramifiedExtension l)) (hω : ∀ k, fr l r (ω k) = ω k)
    (hdet : (frobMat ω).det ≠ 0)
    (a : n → P.R.B) (ha : ∀ i, P.φB^[r] (a i) = a i) (u : n × Fin r → P.R.B)
    (hu : (resMat n ω).map (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B) *ᵥ u = fun j => P.φB^[j.2] (a j.1))
    (j : n × Fin r) : P.φB (u j) = u j := by sorry
