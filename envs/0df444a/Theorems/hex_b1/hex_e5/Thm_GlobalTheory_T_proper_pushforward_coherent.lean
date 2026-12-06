-- Prove2me | Theorems.hex_b1.hex_e5.Thm_GlobalTheory_T_proper_pushforward_coherent
-- name    : GlobalTheory.T.proper_pushforward_coherent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T22:48:09.877674+00:00
-- url     : https://prove2.me/theorems/b1e5a310-a009-5537-832b-5567932c255b
-- title:
--   T: proper pushforward coherent
-- statement:
--   The T construction uses the proper pushforward coherent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProperPushforwardCoherentStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProperPushforwardCoherentStatement.lean#L6-L7

import Mathlib
import Definitions.hex_c1.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperPushforwardCoherent
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_3f.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperPushforwardCoherentStatement
import Theorems.hex_67.hex_d6.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_pushforward

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.proper_pushforward_coherent : ∀ {X Z : Scheme.{0}} [IsLocallyNoetherian X] (φ : Z ⟶ X), IsProper φ → ∀ {G : Z.Modules}, IsCoherent G → IsCoherent ((Scheme.Modules.pushforward φ).obj G) := by sorry
