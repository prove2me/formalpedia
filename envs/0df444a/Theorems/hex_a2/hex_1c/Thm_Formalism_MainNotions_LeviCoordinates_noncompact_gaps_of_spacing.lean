-- Prove2me | Theorems.hex_a2.hex_1c.Thm_Formalism_MainNotions_LeviCoordinates_noncompact_gaps_of_spacing
-- name    : Formalism.MainNotions.LeviCoordinates.noncompact_gaps_of_spacing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:21:22.65925+00:00
-- url     : https://prove2.me/theorems/a21c687c-1d14-5915-97e5-4a38dfd4d006
-- title:
--   Levi Coordinates: noncompact gaps of spacing
-- statement:
--   The Levi Coordinates construction uses the noncompact gaps of spacing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/ExistsTowerOfLocalSetting.lean#L99-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/ExistsTowerOfLocalSetting.lean#L99-L151

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
import Definitions.hex_de.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ExistsTowerOfLocalSetting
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
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.BasicNotions Formalism.BasicNotions.TH

theorem Formalism.MainNotions.LeviCoordinates.noncompact_gaps_of_spacing {D : D7} (P : TPar D) (g : ℚ)
    (hg : 2 * ((D.R.r + D.R.m * P.t : ℕ) : ℚ) ^ 3 + (P.t : ℚ) + 3 ≤ g)
    (h1 : ∀ τ i (h0 : 0 < D.R.m), -P.b τ ⟨0, h0⟩ < P.v τ i)
    (h2 : ∀ τ (i i' : Fin D.R.m), i < i' → g ≤ P.b τ i' - P.b τ i)
    (h3 : ∀ τ (i : Fin D.R.m) (h : i.1 + 1 < D.R.m), P.e τ i < P.b τ ⟨i.1 + 1, h⟩) : NCGaps P := by sorry
