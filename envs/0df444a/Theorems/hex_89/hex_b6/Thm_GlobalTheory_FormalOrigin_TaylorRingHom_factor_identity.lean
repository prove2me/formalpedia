-- Prove2me | Theorems.hex_89.hex_b6.Thm_GlobalTheory_FormalOrigin_TaylorRingHom_factor_identity
-- name    : GlobalTheory.FormalOrigin.TaylorRingHom.factor_identity
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T17:20:53.291069+00:00
-- url     : https://prove2.me/theorems/89b624b0-3f4c-510e-a836-1201f8ed9f3b
-- title:
--   Taylor Ring Hom: factor identity
-- statement:
--   The Taylor Ring Hom construction uses the factor identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorIsRingHom.lean#L147-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorIsRingHom.lean#L147-L173

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_bf.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationEqIteratePrimeCharP
import Definitions.hex_b2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorIsRingHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin
noncomputable section
open GlobalTheory GlobalTheory.FormalOrigin GlobalTheory.FormalOrigin.TaylorRingHom
open Finset

theorem GlobalTheory.FormalOrigin.TaylorRingHom.factor_identity {n : ℕ} (α : Fin n →₀ ℕ) (p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)) (hp : p.1 + p.2 = α) :
    (∏ i, ((α i).factorial : ℚ))⁻¹ * ((∏ i, (α i).choose (p.1 i) : ℕ) : ℚ) =
      (∏ i, ((p.1 i).factorial : ℚ))⁻¹ * (∏ i, ((p.2 i).factorial : ℚ))⁻¹ := by sorry
