-- Prove2me | Theorems.hex_78.hex_c8.Thm_GlobalTheory_InvTranspose_theta_diag
-- name    : GlobalTheory.InvTranspose.theta_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:27:04.81715+00:00
-- url     : https://prove2.me/theorems/78c85fc1-2884-5e2a-a760-9b7c078ac05c
-- title:
--   Inv Transpose: theta diag
-- statement:
--   The Inv Transpose construction uses the theta diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalFunctionDualLabel.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalFunctionDualLabel.lean#L75-L78

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_74.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionDualLabel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Formalism.UG Formalism.IndefR.Mult GlobalTheory.SphPar Polynomial
open GlobalTheory GlobalTheory.InvTranspose
variable {L : Type} [Field L] {n : ℕ}

theorem GlobalTheory.InvTranspose.theta_diag {b : GL (Fin n) L} (hb : (b : Matrix (Fin n) (Fin n) L).BlockTriangular id) (i : Fin n) :
    ((theta b : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i i * (b : Matrix (Fin n) (Fin n) L) i.rev i.rev = 1 := by sorry
