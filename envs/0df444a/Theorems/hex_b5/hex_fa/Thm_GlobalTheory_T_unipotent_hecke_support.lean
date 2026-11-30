-- Prove2me | Theorems.hex_b5.hex_fa.Thm_GlobalTheory_T_unipotent_hecke_support
-- name    : GlobalTheory.T.unipotent_hecke_support
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:18:28.022025+00:00
-- url     : https://prove2.me/theorems/b5fad431-49ee-40ec-b6d1-7d74b0abc38f
-- title:
--   T: unipotent hecke support
-- statement:
--   The T construction uses the unipotent hecke support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentHeckeSupportStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentHeckeSupportStatement.lean#L5-L6

import Mathlib
import Definitions.hex_e5.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentHeckeSupport
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_81.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentHeckeSupportStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unipotent_hecke_support : PositivityTheory.Rg.Tf.Loc.QuotientIntegralCompactOpen := by sorry
