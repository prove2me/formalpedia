-- Prove2me | Theorems.hex_6d.hex_c8.Thm_Formalism_MainNotions_ColumnSystems_Pf_fMk_pol
-- name    : Formalism.MainNotions.ColumnSystems.Pf.fMk_pol
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T15:52:03.520488+00:00
-- url     : https://prove2.me/theorems/6dc831ef-e6f5-5bf1-8ca0-30f287f00a82
-- title:
--   Pf: f Mk pol
-- statement:
--   The Pf construction uses the f Mk pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TopOddNeEndAny.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TopOddNeEndAny.lean#L49-L58

import Definitions.hex_3f.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultMk
import Definitions.hex_f6.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopOddNeEndAny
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
open Formalism.MainNotions.G MvPolynomial
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF X.p X.n') O]

theorem Formalism.MainNotions.ColumnSystems.Pf.fMk_pol (C0 CE1 CE2 : ℝ) (a : IM X) :
    fMk O C0 CE1 CE2 X a ∈ Pol (KK O) (ι := X.TT × Bool) (X.m + 1) (dgMk C0 CE1 CE2 X a) := by sorry
