-- Prove2me | Theorems.hex_73.hex_51.Thm_GlobalTheory_T_geClosed_of_statement_bot
-- name    : GlobalTheory.T.geClosed_of_statement_bot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:10:41.623809+00:00
-- url     : https://prove2.me/theorems/73513469-ddcf-52ad-b1b6-b91c15c38851
-- title:
--   T: ge Closed of statement bot
-- statement:
--   The T construction uses the ge Closed of statement bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GrothendieckExistenceClosedAltBis.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GrothendieckExistenceClosedAltBis.lean#L6-L7

import Mathlib
import Definitions.hex_73.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeClosedOfStatement
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_62.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GrothendieckExistenceClosedAltBis
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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

theorem GlobalTheory.T.geClosed_of_statement_bot : (∀ (R : Type) [CommRing R] [IsNoetherianRing R] (I : Ideal R), IsAdicComplete I R → ∀ (X : Scheme.{0}) [X.Over (Spec (.of R))] [IsSeparated (X ↘ Spec (.of R))] [LocallyOfFiniteType (X ↘ Spec (.of R))] [QuasiCompact (X ↘ Spec (.of R))], Statement I (⊥ : X.IdealSheafData)) → PositivityTheory.FormalThickening.GEClosed := by sorry
