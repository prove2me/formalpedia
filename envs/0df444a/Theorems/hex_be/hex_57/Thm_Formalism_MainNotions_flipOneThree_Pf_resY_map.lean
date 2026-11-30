-- Prove2me | Theorems.hex_be.hex_57.Thm_Formalism_MainNotions_flipOneThree_Pf_resY_map
-- name    : Formalism.MainNotions.flipOneThree.Pf.resY_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:03:04.804148+00:00
-- url     : https://prove2.me/theorems/be57ebb4-ed3a-542b-9a34-4344390231c5
-- title:
--   Pf: res Y map
-- statement:
--   The Pf construction uses the res Y map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/NuOfLoZero.lean#L387-L391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/NuOfLoZero.lean#L387-L391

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

theorem Formalism.MainNotions.flipOneThree.Pf.resY_map (hM : SubMapP) {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (r : ℕ)
    (s : MvPolynomial (Fin (r + 1 + 1) × Fin (r + 1 + 1)) A) : resY B r (map φ s) = map φ (resY A r s) := by sorry
