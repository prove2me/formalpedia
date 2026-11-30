-- Prove2me | Theorems.hex_bb.hex_d7.Thm_P2M_Formalism_MainNotions_KFiniteLowUnitary_kFin_of_lowUnitH__7d85e39af89e
-- name    : P2M_Formalism_MainNotions_KFiniteLowUnitary_kFin_of_lowUnitH__7d85e39af89e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:45:44.917242+00:00
-- url     : https://prove2.me/theorems/bbd79da6-3d9a-513b-8fa5-a480fbcb67ea
-- title:
--   P2 M Formalism Main Notions KFinite Low Unitary k Fin of low Unit H  7d85e39af89e: P2 M Formalism Main Notions KFinite Low Unitary k Fin of low Unit H  7d85e39af89e
-- statement:
--   The P2 M Formalism Main Notions KFinite Low Unitary k Fin of low Unit H  7d85e39af89e construction uses the P2 M Formalism Main Notions KFinite Low Unitary k Fin of low Unit H  7d85e39af89e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/KFinOfLowUnitH.lean#L56-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/KFinOfLowUnitH.lean#L56-L86

import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Definitions.hex_47.hex_68.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KFinOfLowUnitH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.KFiniteLowUnitary
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.TheoremBConstants Formalism.MainNotions.DiscreteSeriesInnerProducts Formalism.MainNotions.CayleySignature Formalism.MainNotions.S.UnitaryLevelOperators
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem P2M_Formalism_MainNotions_KFiniteLowUnitary_kFin_of_lowUnitH__7d85e39af89e {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ}
    {σ : Mat k r → (H →L[ℂ] H)} {w : H} (hw : IsLowUnitH k r ε lam σ w) : IsKFinHpk (k := k) (r := r) σ w := by sorry

alias «Formalism».«MainNotions».«KFiniteLowUnitary».«kFin_of_lowUnitH'» := P2M_Formalism_MainNotions_KFiniteLowUnitary_kFin_of_lowUnitH__7d85e39af89e
