-- Prove2me | Theorems.hex_4b.hex_a0.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_Ar_add
-- name    : Formalism.MainNotions.flipOneThree.Pf.cc_Ar_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:58:40.942788+00:00
-- url     : https://prove2.me/theorems/4ba068e8-203a-5bcd-9885-86320edf1b1d
-- title:
--   Pf: cc Ar add
-- statement:
--   The Pf construction uses the cc Ar add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CcDualWtAnti.lean#L56-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CcDualWtAnti.lean#L56-L66

import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudDefs
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility

theorem Formalism.MainNotions.flipOneThree.Pf.cc_Ar_add {n' m : ℕ} (X Y : Fin n' → Fin (m + 1) → ℤ) : Ar 1 (X + Y) = Ar 1 X + Ar 1 Y := by sorry
