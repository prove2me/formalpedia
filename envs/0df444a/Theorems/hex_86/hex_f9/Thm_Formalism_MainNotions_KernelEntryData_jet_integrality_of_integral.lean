-- Prove2me | Theorems.hex_86.hex_f9.Thm_Formalism_MainNotions_KernelEntryData_jet_integrality_of_integral
-- name    : Formalism.MainNotions.KernelEntryData.jet_integrality_of_integral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:01:26.649151+00:00
-- url     : https://prove2.me/theorems/86f9a778-e7e4-5f3e-bfc3-b41801a7f64e
-- title:
--   Kernel Entry Data: jet integrality of integral
-- statement:
--   The Kernel Entry Data construction uses the jet integrality of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/KernelEntryData.lean#L389-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/KernelEntryData.lean#L389-L390

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_bc.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_KernelEntryData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KernelEntryData
open Formalism.BasicNotions Formalism.MainNotions.G Finset
open TaylorLogMetric

theorem Formalism.MainNotions.KernelEntryData.jet_integrality_of_integral (D : D7) (T : Tor D) (e : FamE D) (h : int22 D T e) : JetIntegralityAwayFromD D T e := by sorry
