-- Prove2me | Theorems.hex_b3.hex_ca.Thm_GlobalTheory_T_coherent_subobject_coherent
-- name    : GlobalTheory.T.coherent_subobject_coherent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:59:02.316658+00:00
-- url     : https://prove2.me/theorems/b3cadadc-0b4d-5bd6-8a65-23bc80f694b6
-- title:
--   T: coherent subobject coherent
-- statement:
--   The T construction uses the coherent subobject coherent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoherentSubobjectCoherentStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoherentSubobjectCoherentStatement.lean#L6-L7

import Mathlib
import Definitions.hex_35.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentSubobjectCoherent
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_e3.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentSubobjectCoherentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coherent_subobject_coherent : ∀ {X : Scheme.{0}} [IsLocallyNoetherian X] {E : X.Modules}, IsCoherent E → ∀ D : Subobject E, (D : X.Modules).IsQuasicoherent → IsCoherent (D : X.Modules) := by sorry
