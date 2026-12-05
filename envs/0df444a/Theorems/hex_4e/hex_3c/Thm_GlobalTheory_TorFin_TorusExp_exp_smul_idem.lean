-- Prove2me | Theorems.hex_4e.hex_3c.Thm_GlobalTheory_TorFin_TorusExp_exp_smul_idem
-- name    : GlobalTheory.TorFin.TorusExp.exp_smul_idem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:15:33.318942+00:00
-- url     : https://prove2.me/theorems/4e3c7c6a-70de-5e96-bb91-280c67eb95de
-- title:
--   Torus Exp: exp smul idem
-- statement:
--   The Torus Exp construction uses the exp smul idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExponentialProjection.lean#L16-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExponentialProjection.lean#L16-L40

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_24.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExponentialProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.TorusExp
variable {n : ℕ}

theorem GlobalTheory.TorFin.TorusExp.exp_smul_idem {p : Matrix (Fin n) (Fin n) ℂ} (hp : p * p = p) (a : ℂ) :
    NormedSpace.exp (a • p) = 1 + (Complex.exp a - 1) • p := by sorry
