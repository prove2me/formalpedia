-- Prove2me | Theorems.hex_b0.hex_fd.Thm_GlobalTheory_InvTranspose_chiDelta_theta
-- name    : GlobalTheory.InvTranspose.chiDelta_theta
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:54:22.057661+00:00
-- url     : https://prove2.me/theorems/b0fd787a-c46b-51dd-989b-9458539cecc0
-- title:
--   Inv Transpose: chi Delta theta
-- statement:
--   The Inv Transpose construction uses the chi Delta theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalFunctionDualLabel.lean#L183-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalFunctionDualLabel.lean#L183-L198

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
variable (E : Type) [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) {n : ℕ}

theorem GlobalTheory.InvTranspose.chiDelta_theta (α : Fin n → ℂ) {b : GL (Fin n) (P.adicCompletion E)}
    (hb : (b : Matrix (Fin n) (Fin n) (P.adicCompletion E)).BlockTriangular id) :
    chiDelta E P α (theta b) = chiDelta E P (fun i => (α i.rev)⁻¹) b := by sorry
