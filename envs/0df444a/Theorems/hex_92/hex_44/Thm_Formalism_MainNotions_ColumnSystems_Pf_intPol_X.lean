-- Prove2me | Theorems.hex_92.hex_44.Thm_Formalism_MainNotions_ColumnSystems_Pf_intPol_X
-- name    : Formalism.MainNotions.ColumnSystems.Pf.intPol_X
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:06:24.997479+00:00
-- url     : https://prove2.me/theorems/924471de-af5b-5b33-977f-4bf8e37f45d2
-- title:
--   Pf: int Pol X
-- statement:
--   The Pf construction uses the int Pol X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/DivDerZero.lean#L54-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/DivDerZero.lean#L54-L54

import Definitions.hex_6c.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CthMonomial
import Definitions.hex_54.hex_10.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_DivDerZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero (KK O)] {N r : ℕ} [NeZero r]

theorem Formalism.MainNotions.ColumnSystems.Pf.intPol_X {σ : Type} (v : σ) : (X v : MvPolynomial σ (KK O)) ∈ IntPol O σ := by sorry
