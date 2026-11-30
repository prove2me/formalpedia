-- Prove2me | Theorems.hex_6b.hex_7e.Thm_GlobalTheory_CompanionTheory_ConeRes_logDer_apply
-- name    : GlobalTheory.CompanionTheory.ConeRes.logDer_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:16:19.473882+00:00
-- url     : https://prove2.me/theorems/6b7e9e4b-9317-4567-b49b-28d37e01aba8
-- title:
--   Cone Res: log Der apply
-- statement:
--   The Cone Res construction uses the log Der apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LaurentPartialDerivationUnique.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LaurentPartialDerivationUnique.lean#L31-L33

import Mathlib
import Definitions.hex_6e.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LaurentPartialDerivationUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeRes
open AddMonoidAlgebra
variable {K : Type} [Field K] {d : ℕ}

theorem GlobalTheory.CompanionTheory.ConeRes.logDer_apply (D : Derivation K (AddMonoidAlgebra K (Fin d →₀ ℤ))
    (AddMonoidAlgebra K (Fin d →₀ ℤ))) (m : Fin d →₀ ℤ) :
    logDer D m = single (-m) 1 * D (single m 1) := by sorry
