-- Prove2me | Theorems.hex_d1.hex_4b.Thm_UpperTheory_Lit_Bur_HermCongr_exists_congr_one
-- name    : UpperTheory.Lit.Bur.HermCongr.exists_congr_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:20:02.452483+00:00
-- url     : https://prove2.me/theorems/d14bf513-1296-533d-a017-fea652cb4f28
-- title:
--   Herm Congr: exists congr one
-- statement:
--   The Herm Congr construction uses the exists congr one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/HermitianFormPosCongruentIdentity.lean#L18-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/HermitianFormPosCongruentIdentity.lean#L18-L78

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_32.hex_d2.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_HermitianFormPosCongruentIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.HermCongr

theorem UpperTheory.Lit.Bur.HermCongr.exists_congr_one {m : ℕ} {J₀ : Matrix (Fin m) (Fin m) ℂ} (hH : J₀ᴴ = J₀)
    (hp : ∀ x : Fin m → ℂ, x ≠ 0 → 0 < (Formalism.QuantumDeterminants.herm J₀ x x).re) :
    ∃ A Ai : Matrix (Fin m) (Fin m) ℂ, A * Ai = 1 ∧ Ai * A = 1 ∧ Aᴴ * J₀ * A = 1 := by sorry
