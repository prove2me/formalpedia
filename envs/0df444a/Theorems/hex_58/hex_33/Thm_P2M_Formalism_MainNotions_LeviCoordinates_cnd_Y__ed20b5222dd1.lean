-- Prove2me | Theorems.hex_58.hex_33.Thm_P2M_Formalism_MainNotions_LeviCoordinates_cnd_Y__ed20b5222dd1
-- name    : P2M_Formalism_MainNotions_LeviCoordinates_cnd_Y__ed20b5222dd1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:04:00.248914+00:00
-- url     : https://prove2.me/theorems/5833cffa-f321-51d1-81f4-a8a2f09563a8
-- title:
--   P2 M Formalism Main Notions Levi Coordinates cnd Y  ed20b5222dd1: P2 M Formalism Main Notions Levi Coordinates cnd Y  ed20b5222dd1
-- statement:
--   The P2 M Formalism Main Notions Levi Coordinates cnd Y  ed20b5222dd1 construction uses the P2 M Formalism Main Notions Levi Coordinates cnd Y  ed20b5222dd1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CndDiamOfProved.lean#L76-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CndDiamOfProved.lean#L76-L105

import Definitions.hex_f3.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndDiamOfKnown
import Definitions.hex_38.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndDiamOfProved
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
open Formalism.HermitianLatticeCounting.S7 (P0 b1 Ydat)

theorem P2M_Formalism_MainNotions_LeviCoordinates_cnd_Y__ed20b5222dd1 (n f : ℕ) (rd g b : ℝ) (hn : 1 ≤ n) (hf : 1 ≤ f) (hrd : 1 ≤ rd) (hg : 1 ≤ g) (hb : 2 ≤ b) :
    Ydat n f rd g b ≤ Ydat n f rd (g * (n : ℝ) ^ 4 * (f : ℝ) ^ 2) b ∧
      Ydat n f rd (g * (n : ℝ) ^ 4 * (f : ℝ) ^ 2) b ≤ Ydat n f rd g b ^ 7 := by sorry

alias «Formalism».«MainNotions».«LeviCoordinates».«cnd_Y'» := P2M_Formalism_MainNotions_LeviCoordinates_cnd_Y__ed20b5222dd1
