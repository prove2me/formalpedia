-- Prove2me | Theorems.hex_73.hex_6e.Thm_Formalism_MainNotions_BridgeCSchur_Aop_inner
-- name    : Formalism.MainNotions.BridgeCSchur.Aop_inner
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:45:56.520428+00:00
-- url     : https://prove2.me/theorems/736ee146-4c14-4c9e-a85f-29e0c306dad4
-- title:
--   Bridge CSchur: Aop inner
-- statement:
--   The Bridge CSchur construction uses the Aop inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSchur.lean#L291-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSchur.lean#L291-L292

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSchur
open Formalism.MainNotions.S
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] [MeasurableInv G]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μ : Measure G} {ρ : G → (H →L[ℂ] H)}
variable [CompleteSpace H]

theorem Formalism.MainNotions.BridgeCSchur.Aop_inner (h : SqRep μ ρ) (v v' w w' : H) : ⟪w, Aop h v v' w'⟫_ℂ = Iint μ ρ v w v' w' := by sorry
