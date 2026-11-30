-- Prove2me | Theorems.hex_ba.hex_d3.Thm_Formalism_MainNotions_StandardLatticesGL3_HeckeU_sq_AF
-- name    : Formalism.MainNotions.StandardLatticesGL3.HeckeU.sq_AF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:50:34.308297+00:00
-- url     : https://prove2.me/theorems/bad38501-8d9e-55dc-a8f5-b768acc24975
-- title:
--   Hecke U: sq AF
-- statement:
--   The Hecke U construction uses the sq AF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/StandardLatticesGL3.lean#L420-L423
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/StandardLatticesGL3.lean#L420-L423

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLatticesGL3
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions.TaylorLogMetric
open scoped Pointwise

theorem Formalism.MainNotions.StandardLatticesGL3.HeckeU.sq_AF {D : D7} {N : ℕ} (χ : HeckeU D N) (t : (AE D)ˣ) (ht : sgU D t = t) : χ.f t ^ 2 = 1 := by sorry
