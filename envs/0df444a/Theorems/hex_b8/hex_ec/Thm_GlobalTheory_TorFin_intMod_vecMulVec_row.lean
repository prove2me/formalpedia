-- Prove2me | Theorems.hex_b8.hex_ec.Thm_GlobalTheory_TorFin_intMod_vecMulVec_row
-- name    : GlobalTheory.TorFin.intMod_vecMulVec_row
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:42:36.055558+00:00
-- url     : https://prove2.me/theorems/b8ec1735-8c6c-5d96-9deb-a800350917e1
-- title:
--   Tor Fin: int Mod vec Mul Vec row
-- statement:
--   The Tor Fin construction uses the int Mod vec Mul Vec row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralModuleRankOneRight.lean#L27-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralModuleRankOneRight.lean#L27-L60

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModuleRankOneLeftStatement
import Definitions.hex_c7.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModuleRankOneRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open GlobalTheory GlobalTheory.TorFin

theorem GlobalTheory.TorFin.intMod_vecMulVec_row : ∀ (n : ℕ) (A : Type) [Ring A] [Algebra ℂ A] (ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] A),
    IsLieRep ρ → ∀ v φ : Fin n → ℂ, φ ⬝ᵥ v = 1 →
      IsIntMod (invAlg ρ) (leftIdl ρ {Y | ∃ ψ, ψ ⬝ᵥ v = 0 ∧ Y = vecMulVec v ψ}) (ρ (vecMulVec v φ)) := by sorry
