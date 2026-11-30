-- Prove2me | Theorems.hex_a2.hex_64.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_prime_count_of_psi
-- name    : Formalism.HermitianLattices.Ext.PrimesInProgressions.prime_count_of_psi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T07:17:40.933826+00:00
-- url     : https://prove2.me/theorems/a2644987-945f-5542-8441-c6e351cb34bb
-- title:
--   Primes In Progressions: prime count of psi
-- statement:
--   The Primes In Progressions construction uses the prime count of psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/JacobiCharacterSums/PrimeCountOfPsi.lean#L12-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/JacobiCharacterSums/PrimeCountOfPsi.lean#L12-L91

import Definitions.hex_42.hex_fd.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTEOf
import Definitions.hex_ad.hex_fd.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTPiC
import Definitions.hex_2e.hex_89.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PrimeCountOfPsi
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

theorem Formalism.HermitianLattices.Ext.PrimesInProgressions.prime_count_of_psi : PiOf := by sorry
