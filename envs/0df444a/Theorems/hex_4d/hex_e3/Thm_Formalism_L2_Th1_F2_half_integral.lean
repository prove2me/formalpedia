-- Prove2me | Theorems.hex_4d.hex_e3.Thm_Formalism_L2_Th1_F2_half_integral
-- name    : Formalism.L2.Th1.F2.half_integral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:44:32.20735+00:00
-- url     : https://prove2.me/theorems/4de343e6-ad50-50b2-bbf9-d857795faad1
-- title:
--   F2: half integral
-- statement:
--   The F2 construction uses the half integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/Bridge.lean#L71-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/Bridge.lean#L71-L79

import Definitions.hex_61.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_IsLatClosure
import Definitions.hex_3b.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_ExistsInitialThetaValue
import Definitions.hex_91.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open NumberField Polynomial
open scoped Pointwise
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5

theorem Formalism.L2.Th1.F2.half_integral (K : Type) [Field K] [NumberField K] (d : ℕ) (hd4 : d % 4 = 3) (y : K) (hy : y ^ 2 = -(d : K)) :
    IsIntegral ℤ ((1 + y) / 2) := by sorry
