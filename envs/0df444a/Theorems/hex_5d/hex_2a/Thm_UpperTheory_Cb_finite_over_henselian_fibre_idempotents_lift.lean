-- Prove2me | Theorems.hex_5d.hex_2a.Thm_UpperTheory_Cb_finite_over_henselian_fibre_idempotents_lift
-- name    : UpperTheory.Cb.finite_over_henselian_fibre_idempotents_lift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:06:49.804212+00:00
-- url     : https://prove2.me/theorems/5d2a209a-9d8c-55c2-b3b9-7267a89f2b3c
-- title:
--   Cb: finite over henselian fibre idempotents lift
-- statement:
--   The Cb construction uses the finite over henselian fibre idempotents lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/FiniteOverHenselianFibreIdempotentsLift.lean#L265-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/FiniteOverHenselianFibreIdempotentsLift.lean#L265-L283

import Mathlib
import Definitions.hex_bb.hex_48.Def_Development_EtaleCohomology_EtaleSheaves_FibreIdem
import Definitions.hex_85.hex_ae.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_FiniteOverHenselianFibreIdempotentsLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.StandardEtaleChartsIdempotentGluing LateralTheory.E.StdChartsProof
open UpperTheory.Cb.RestrictionHomomorphisms

theorem UpperTheory.Cb.finite_over_henselian_fibre_idempotents_lift :
    LateralTheory.E.LZProperCut.LZHensFinite → LateralTheory.E.StdChartsProof.FibreIdem := by sorry
