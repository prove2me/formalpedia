-- Prove2me | Theorems.hex_66.hex_4c.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_zero_sum_bound_lossy
-- name    : Formalism.HermitianLattices.Ext.PrimesInProgressions.zero_sum_bound_lossy
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T07:16:29.718857+00:00
-- url     : https://prove2.me/theorems/664c14f4-7fd8-5b26-97e5-051706ccb65a
-- title:
--   Primes In Progressions: zero sum bound lossy
-- statement:
--   The Primes In Progressions construction uses the zero sum bound lossy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/JacobiCharacterSums/PNTZSumL.lean#L30-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/JacobiCharacterSums/PNTZSumL.lean#L30-L193

import Definitions.hex_20.hex_f9.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTDHBSt
import Definitions.hex_61.hex_ce.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTZSum
import Definitions.hex_3a.hex_8e.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTZSumL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Complex Classical
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.PrimesInProgressions
open Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds Formalism.ZeroFreeDirichlet

theorem Formalism.HermitianLattices.Ext.PrimesInProgressions.zero_sum_bound_lossy : ZeroSumOfB := by sorry
