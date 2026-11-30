-- Prove2me | Theorems.hex_9a.hex_98.Thm_Formalism_MainNotions_BridgeLemma_inner_map_inv_eq
-- name    : Formalism.MainNotions.BridgeLemma.inner_map_inv_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:20:53.767158+00:00
-- url     : https://prove2.me/theorems/9a98683a-382d-4034-bc5b-6f80733dc812
-- title:
--   Bridge Lemma: inner map inv eq
-- statement:
--   The Bridge Lemma construction uses the inner map inv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionConvolutionIdentity.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionConvolutionIdentity.lean#L36-L39

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_65.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionConvolutionIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory
open scoped InnerProductSpace ComplexOrder ENNReal
variable {G : Type} [Group G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Formalism.MainNotions.BridgeLemma.inner_map_inv_eq (σ : G →* (H →L[ℂ] H)) (hU : ∀ g x, ‖σ g x‖ = ‖x‖) (g : G) (x y : H) :
    ⟪x, σ g⁻¹ y⟫_ℂ = ⟪σ g x, y⟫_ℂ := by sorry
