-- Prove2me | Theorems.hex_4a.hex_e3.Thm_Formalism_MainNotions_ColumnSystems_Pf_inWj_div
-- name    : Formalism.MainNotions.ColumnSystems.Pf.inWj_div
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T03:06:38.425016+00:00
-- url     : https://prove2.me/theorems/4ae35c2a-5899-5146-8f3c-a7dcd8386adf
-- title:
--   Pf: in Wj div
-- statement:
--   The Pf construction uses the in Wj div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MultidegAdd.lean#L228-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MultidegAdd.lean#L228-L236

import Definitions.hex_3c.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_RestRawTail1Of
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_c9.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultidegAdd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.MainNotions.ColumnSystems.Pf.inWj_div (hw : w ≠ 0) {τ : Type} {P : MvPolynomial τ (KK O)} {a b : ℕ} (h : InWj w P (a + b)) :
    InWj w (C ((algebraMap O (KK O) w ^ a)⁻¹) * P) b := by sorry
