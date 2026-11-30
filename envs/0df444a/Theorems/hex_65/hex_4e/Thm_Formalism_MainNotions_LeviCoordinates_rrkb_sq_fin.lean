-- Prove2me | Theorems.hex_65.hex_4e.Thm_Formalism_MainNotions_LeviCoordinates_rrkb_sq_fin
-- name    : Formalism.MainNotions.LeviCoordinates.rrkb_sq_fin
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:59:56.978879+00:00
-- url     : https://prove2.me/theorems/654edcc1-8494-408c-aec8-9e1046fe42ca
-- title:
--   Levi Coordinates: rrkb sq fin
-- statement:
--   The Levi Coordinates construction uses the rrkb sq fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/RrkbLeOneAddSq.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/RrkbLeOneAddSq.lean#L32-L36

import Definitions.hex_70.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrkAesmTsum
import Definitions.hex_05.hex_53.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrkbLeOneAddSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {μ : Measure G} [SigmaFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  {Γ : Subgroup G} [Countable Γ] {D : Set G}
omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] [SigmaFinite μ]

theorem Formalism.MainNotions.LeviCoordinates.rrkb_sq_fin (f : Lp ℂ 2 (μ.restrict D)) : ∫⁻ y in D, ‖(f : G → ℂ) y‖ₑ ^ 2 ∂μ ≠ ∞ := by sorry
