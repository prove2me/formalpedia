-- Prove2me | Theorems.hex_b6.hex_30.Thm_P2M_Formalism_MainNotions_flipOneThree_Pf_shapeC_lo__1e52f57d0336
-- name    : P2M_Formalism_MainNotions_flipOneThree_Pf_shapeC_lo__1e52f57d0336
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:07:03.181915+00:00
-- url     : https://prove2.me/theorems/b63041a6-dac9-5d37-ace7-41ecd9463f9b
-- title:
--   P2 M Formalism Main Notions flip One Three Pf shape C lo  1e52f57d0336: P2 M Formalism Main Notions flip One Three Pf shape C lo  1e52f57d0336
-- statement:
--   The P2 M Formalism Main Notions flip One Three Pf shape C lo  1e52f57d0336 construction uses the P2 M Formalism Main Notions flip One Three Pf shape C lo  1e52f57d0336 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/NuOfLoZero.lean#L165-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/NuOfLoZero.lean#L165-L174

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

theorem P2M_Formalism_MainNotions_flipOneThree_Pf_shapeC_lo__1e52f57d0336 : shapeC (2 * ccl) (fun j => nuOf (_root_.Formalism.MainNotions.flipOneThree.Pf.dualWt (lam - wtPQ (mm + 1) P Q)) (midI mm j)) =
    nuOf (_root_.Formalism.MainNotions.flipOneThree.Pf.dualWt (lam - wtPQ (mm + 1) P Q)) := by sorry

alias «Formalism».«MainNotions».«flipOneThree».«Pf».«shapeC_lo'» := P2M_Formalism_MainNotions_flipOneThree_Pf_shapeC_lo__1e52f57d0336
