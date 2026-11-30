-- Prove2me | Theorems.hex_d7.hex_1e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_par_sub
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.th_par_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:34:59.736134+00:00
-- url     : https://prove2.me/theorems/d71e7c5a-6f84-4a90-986e-67bd4b1b9efb
-- title:
--   Pf: th par sub
-- statement:
--   The Pf construction uses the th par sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TripleSumComm.lean#L75-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TripleSumComm.lean#L75-L81

import Definitions.hex_2a.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThLinKConst
import Definitions.hex_2a.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TripleSumComm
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
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lamF altF)
variable {p : ℕ} [hp : Fact p.Prime] {n' r0 r1 : ℕ} {K' : Type} [Field K'] [Algebra (K0 p) K']

theorem Formalism.MainNotions.FormalGroupSystem.Pf.th_par_sub (hev : Even n') (s : Fin n') (d : ℕ) : IsOddPos (posSub s (2 * d)) ↔ IsOddPos s := by sorry
