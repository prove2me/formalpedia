-- Prove2me | Theorems.hex_82.hex_dc.Thm_Formalism_MainNotions_flipOneThree_Pf_nuOf_lam_zero
-- name    : Formalism.MainNotions.flipOneThree.Pf.nuOf_lam_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:02:14.283649+00:00
-- url     : https://prove2.me/theorems/82dcc56e-85f5-5214-ae8a-47caf5471705
-- title:
--   Pf: nu Of lam zero
-- statement:
--   The Pf construction uses the nu Of lam zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/NuOfLoZero.lean#L114-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/NuOfLoZero.lean#L114-L116

import Definitions.hex_13.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
import Definitions.hex_de.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsIffIntegral
import Definitions.hex_75.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_NuOfLoZero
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
variable (mm ccl P Q : ℕ) (lam : Fin (mm + 1 + 1) → ℤ) (h0 : lam 0 = (P : ℤ) + ccl)
  (hl : lam (Fin.last (mm + 1)) = -((Q : ℤ) + ccl))
  (hmid : ∀ i : Fin (mm + 1 + 1), 0 < i.val → i.val < mm + 1 → |lam i| ≤ ccl)
include h0 hl

theorem Formalism.MainNotions.flipOneThree.Pf.nuOf_lam_zero : nuOf lam 0 = P + Q + 2 * ccl := by sorry
