-- Prove2me | Theorems.hex_aa.hex_a4.Thm_Formalism_MainNotions_LeviCoordinates_CSize_type_mass
-- name    : Formalism.MainNotions.LeviCoordinates.CSize.type_mass
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:24:38.208143+00:00
-- url     : https://prove2.me/theorems/aaa4d35a-1c08-444d-a939-14e3aac15953
-- title:
--   CSize: type mass
-- statement:
--   The CSize construction uses the type mass property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L140-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L140-L145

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

theorem Formalism.MainNotions.LeviCoordinates.CSize.type_mass (hD : S.Density) {J : ℕ} (c : Composition J) (hJ1 : 1 ≤ J) (hJq : J ≤ X.qq) (hn0 : 1 ≤ X.I.n - 2 * J) :
    X.μ (S.str J c) ≤ ENNReal.ofReal (X.I.vol X.μf X.fund * S.kap J c) := by sorry
