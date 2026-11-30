-- Prove2me | Theorems.hex_61.hex_44.Thm_Formalism_MainNotions_flipOneThree_Pf_rowDeg_add
-- name    : Formalism.MainNotions.flipOneThree.Pf.rowDeg_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:37:20.786046+00:00
-- url     : https://prove2.me/theorems/61442f24-4c62-58f4-9981-ad10af3a65e3
-- title:
--   Pf: row Deg add
-- statement:
--   The Pf construction uses the row Deg add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/NuOfLoZero.lean#L182-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/NuOfLoZero.lean#L182-L183

import Definitions.hex_13.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
import Definitions.hex_de.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsIffIntegral
import Definitions.hex_75.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_NuOfLoZero
import Theorems.hex_c3.hex_72.Thm_Formalism_GradedWeylDivisibility_rowDeg_add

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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems

theorem Formalism.MainNotions.flipOneThree.Pf.rowDeg_add {k n : ℕ} (u v : Fin k × Fin n →₀ ℕ) (a : Fin k) : rowDeg (u + v) a = rowDeg u a + rowDeg v a := by sorry
