-- Prove2me | Theorems.hex_72.hex_10.Thm_Formalism_MainNotions_LeviCoordinates_cu_NObj_inner_zero
-- name    : Formalism.MainNotions.LeviCoordinates.cu_NObj.inner_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:23:27.601396+00:00
-- url     : https://prove2.me/theorems/7210850e-2acb-568c-8577-53135d5f1f83
-- title:
--   cu NObj: inner zero
-- statement:
--   The cu NObj construction uses the inner zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CuspidalRangeOfReproUnipotent.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CuspidalRangeOfReproUnipotent.lean#L69-L72

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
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
attribute [instance] cu_NObj.sN cu_NObj.sNf
open Formalism.MainNotions.LeviCoordinates.cu_NObj
variable {X : CData} (O : cu_NObj X)

theorem Formalism.MainNotions.LeviCoordinates.cu_NObj.inner_zero {x : X.I.GA} (h : O.PhPZero x) : ∀ᵐ y ∂O.lam, ∫ n, X.φ (x⁻¹ * (n * y)) ∂O.μNA = 0 := by sorry
