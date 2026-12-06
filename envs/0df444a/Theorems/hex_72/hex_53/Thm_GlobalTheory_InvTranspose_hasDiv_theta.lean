-- Prove2me | Theorems.hex_72.hex_53.Thm_GlobalTheory_InvTranspose_hasDiv_theta
-- name    : GlobalTheory.InvTranspose.hasDiv_theta
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:57:30.935852+00:00
-- url     : https://prove2.me/theorems/72537922-24c8-5871-9e45-62bec42ff869
-- title:
--   Inv Transpose: has Div theta
-- statement:
--   The Inv Transpose construction uses the has Div theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalFunctionDualLabel.lean#L91-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalFunctionDualLabel.lean#L91-L113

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
variable [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.InvTranspose.hasDiv_theta {O : Subring L} {d : List ℤ} (hd : d.length = n) {g : GL (Fin n) L} (h : HasDiv O d g) :
    HasDiv O (dualLab d) (theta g) := by sorry
