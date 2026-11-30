-- Prove2me | Theorems.hex_84.hex_ff.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_weight_ind
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.weight_ind
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:27:23.181412+00:00
-- url     : https://prove2.me/theorems/84ff804d-8716-5932-aec7-c090a788d50a
-- title:
--   Pf: weight ind
-- statement:
--   The Pf construction uses the weight ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GShiftRowGenMonomial.lean#L227-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/GShiftRowGenMonomial.lean#L227-L235

import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_8e.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GShiftRowGenMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems

theorem Formalism.MainNotions.FormalGroupSystem.Pf.weight_ind {k n : ℕ} (r : ℕ) (d : Fin k × Fin n →₀ ℕ) :
    Finsupp.weight (htW (fun a : Fin k => if a.val < r then (1 : ℤ) else 0) n) d = (piR r d : ℤ) := by sorry
