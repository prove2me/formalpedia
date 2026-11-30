-- Prove2me | Theorems.hex_94.hex_84.Thm_Formalism_MainNotions_LeviCoordinates_CSize_compl_Mod_le
-- name    : Formalism.MainNotions.LeviCoordinates.CSize.compl_Mod_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:18:11.351999+00:00
-- url     : https://prove2.me/theorems/94847745-39f8-5d0c-8a1b-3d5573e85dab
-- title:
--   CSize: compl Mod le
-- statement:
--   The CSize construction uses the compl Mod le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L157-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L157-L163

import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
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
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.LeviCoordinates.CSize
variable {X : CData} (S : CSize X)

theorem Formalism.MainNotions.LeviCoordinates.CSize.compl_Mod_le (hS : S.Strata) (hD : S.Density) {C₁ : ℝ} (hts : cn_tauS X C₁ ≤ 1 / 2) (hn : 2 * X.qq + 1 ≤ X.I.n) :
    X.μ (S.Mod C₁)ᶜ ≤ ∑ J ∈ Finset.Icc 1 X.qq, ∑ c : Composition J, ENNReal.ofReal (X.I.vol X.μf X.fund * S.kap J c) := by sorry
