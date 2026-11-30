-- Prove2me | Theorems.hex_6c.hex_0e.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_central_of_coeff
-- name    : Formalism.MainNotions.N.PlaceLabelTeichmuller.central_of_coeff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:32:19.654628+00:00
-- url     : https://prove2.me/theorems/6c0ee542-a15d-5440-911f-47130e36b64c
-- title:
--   Place Label Teichmuller: central of coeff
-- statement:
--   The Place Label Teichmuller construction uses the central of coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PlaceLabelTeichmuller.lean#L101-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PlaceLabelTeichmuller.lean#L101-L126

import Mathlib
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f8.hex_13.Def_Formalism_PadicSubsetSums_StableGradedCounts_FixedByAutomorphismInField
import Definitions.hex_d8.hex_14.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRGoodDualStable
import Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.PlaceLabelTeichmuller
variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, Group (G i)] [∀ i, Finite (G i)]

theorem Formalism.MainNotions.N.PlaceLabelTeichmuller.central_of_coeff {H : Type} [Group H] (x : MonoidAlgebra ℂ H)
    (h : ∀ g k, x.coeff (k * g⁻¹) = x.coeff (g⁻¹ * k)) (a : MonoidAlgebra ℂ H) : x * a = a * x := by sorry
