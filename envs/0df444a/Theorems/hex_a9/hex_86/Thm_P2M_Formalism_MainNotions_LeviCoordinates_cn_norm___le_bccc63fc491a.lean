-- Prove2me | Theorems.hex_a9.hex_86.Thm_P2M_Formalism_MainNotions_LeviCoordinates_cn_norm___le_bccc63fc491a
-- name    : P2M_Formalism_MainNotions_LeviCoordinates_cn_norm___le_bccc63fc491a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:04:00.387662+00:00
-- url     : https://prove2.me/theorems/a986c1ce-89d0-53c4-b780-c6a3b0a6ab14
-- title:
--   P2 M Formalism Main Notions Levi Coordinates cn norm   le bccc63fc491a: P2 M Formalism Main Notions Levi Coordinates cn norm   le bccc63fc491a
-- statement:
--   The P2 M Formalism Main Notions Levi Coordinates cn norm   le bccc63fc491a construction uses the P2 M Formalism Main Notions Levi Coordinates cn norm   le bccc63fc491a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurableSetReg.lean#L56-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurableSetReg.lean#L56-L76

import Definitions.hex_de.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnDensNonneg
import Definitions.hex_ed.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnKappaBoundAbs
import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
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

theorem P2M_Formalism_MainNotions_LeviCoordinates_cn_norm___le_bccc63fc491a (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) (y : X.I.GA) :
    ‖X.φ y‖ ≤ fdegAll X.I X.σ X.w * (X.e 1).re := by sorry

alias «Formalism».«MainNotions».«LeviCoordinates».«cn_norm_φ_le» := P2M_Formalism_MainNotions_LeviCoordinates_cn_norm___le_bccc63fc491a
