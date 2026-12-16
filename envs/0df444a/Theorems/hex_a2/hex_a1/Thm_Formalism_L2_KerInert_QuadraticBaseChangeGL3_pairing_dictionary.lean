-- Prove2me | Theorems.hex_a2.hex_a1.Thm_Formalism_L2_KerInert_QuadraticBaseChangeGL3_pairing_dictionary
-- name    : Formalism.L2.KerInert.QuadraticBaseChangeGL3.pairing_dictionary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:02:42.675131+00:00
-- url     : https://prove2.me/theorems/a2a10b26-0b78-579f-9959-38f689f6303d
-- title:
--   Quadratic Base Change GL3: pairing dictionary
-- statement:
--   The Quadratic Base Change GL3 construction uses the pairing dictionary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/QuadraticBaseChangeGL3.lean#L60-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/QuadraticBaseChangeGL3.lean#L60-L78

import Definitions.hex_e0.hex_ad.Def_Formalism_LocalToGlobal_InertKernelTheory_DelPolOfTies
import Definitions.hex_13.hex_a5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_QuadraticBaseChangeGL3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.QuadraticBaseChangeGL3
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.KerInert.K2 Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelSeries

theorem Formalism.L2.KerInert.QuadraticBaseChangeGL3.pairing_dictionary : PairDict := by sorry
