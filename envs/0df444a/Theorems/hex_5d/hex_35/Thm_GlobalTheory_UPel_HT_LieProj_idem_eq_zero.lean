-- Prove2me | Theorems.hex_5d.hex_35.Thm_GlobalTheory_UPel_HT_LieProj_idem_eq_zero
-- name    : GlobalTheory.UPel.HT.LieProj.idem_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:17:20.788484+00:00
-- url     : https://prove2.me/theorems/5d356f1c-1654-50de-86f8-168341e32740
-- title:
--   Lie Proj: idem eq zero
-- statement:
--   The Lie Proj construction uses the idem eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieRepresentationSpectralProjectors.lean#L129-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieRepresentationSpectralProjectors.lean#L129-L135

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_71.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRepresentationSpectralProjectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieProj

theorem GlobalTheory.UPel.HT.LieProj.idem_eq_zero {g : ℕ} {P : Matrix (Fin g) (Fin g) ℂ} (h : P * P = P) (ht : P.trace = 0) : P = 0 := by sorry
