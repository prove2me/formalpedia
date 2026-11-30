-- Prove2me | Theorems.hex_60.hex_27.Thm_GlobalTheory_CompanionTheory_PowerDerivation_derivation_inv_of_eq
-- name    : GlobalTheory.CompanionTheory.PowerDerivation.derivation_inv_of_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:19:33.325233+00:00
-- url     : https://prove2.me/theorems/6027ac26-e144-4b4d-ba3d-d13b9c256cc3
-- title:
--   Power Derivation: derivation inv of eq
-- statement:
--   The Power Derivation construction uses the derivation inv of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MultiplicativeDerivationRank.lean#L76-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MultiplicativeDerivationRank.lean#L76-L84

import Mathlib
import Definitions.hex_0f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultiplicativeDerivationRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PowerDerivation
open Polynomial
variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R]

theorem GlobalTheory.CompanionTheory.PowerDerivation.derivation_inv_of_eq (D : Derivation k R R) {z w : R} (hz : D z = z) (hw : z * w = 1) :
    D w = -w := by sorry
