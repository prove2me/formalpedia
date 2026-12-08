-- Prove2me | Theorems.hex_69.hex_17.Thm_Formalism_MainNotions_ColumnSystems_Pf_FacSys_liftable
-- name    : Formalism.MainNotions.ColumnSystems.Pf.FacSys.liftable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T03:06:32.1046+00:00
-- url     : https://prove2.me/theorems/69178c0f-1ce0-5aa2-8620-0e05d9ce7daf
-- title:
--   Fac Sys: liftable
-- statement:
--   The Fac Sys construction uses the liftable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MultidegAdd.lean#L274-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MultidegAdd.lean#L274-L384

import Definitions.hex_3c.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_RestRawTail1Of
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_c9.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultidegAdd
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
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc} [NeZero X.m] [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {w : O} {mm : ℝ} {n o : ℕ} {σ : RHH O X}

theorem Formalism.MainNotions.ColumnSystems.Pf.FacSys.liftable (hw : w ≠ 0) (F : FacSys C0 Cde CE1 CE2 X O w mm n o σ) :
    σ ∈ liftSub C0 Cde CE1 CE2 X O w mm n o := by sorry
