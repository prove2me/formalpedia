-- Prove2me | Theorems.hex_89.hex_f7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_par_one
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.th_par_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:26:53.314943+00:00
-- url     : https://prove2.me/theorems/89f7adda-65b5-564b-9170-d7cb129088d3
-- title:
--   Pf: th par one
-- statement:
--   The Pf construction uses the th par one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TripleSumComm.lean#L83-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TripleSumComm.lean#L83-L86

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.th_par_one (hev : Even n') (s : Fin n') : IsOddPos (posAdd s 1) ↔ ¬ IsOddPos s := by sorry
