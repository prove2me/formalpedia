-- Prove2me | Theorems.hex_da.hex_12.Thm_Formalism_MainNotions_LemmaBAlt_total_contraction_exterior_one
-- name    : Formalism.MainNotions.LemmaBAlt.total_contraction_exterior_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:33:41.433199+00:00
-- url     : https://prove2.me/theorems/da12f8a1-17bc-5fb2-ac4d-06299937c31f
-- title:
--   Lemma BAlt: total contraction exterior one
-- statement:
--   The Lemma BAlt construction uses the total contraction exterior one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L610-L615
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L610-L615

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.G.GLWeightTheory
variable {N n : ℕ} (LL : Letters (Fin N)) (S : Set (Fin N)) (jj : Fin n)

theorem Formalism.MainNotions.LemmaBAlt.total_contraction_exterior_one {P : Type*} [CommRing P] (u : Fin n → P) : totalContraction u (extOne : Finset (Fin n) → P) = 0 := by sorry
