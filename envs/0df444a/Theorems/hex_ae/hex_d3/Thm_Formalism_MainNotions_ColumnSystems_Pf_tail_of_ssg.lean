-- Prove2me | Theorems.hex_ae.hex_d3.Thm_Formalism_MainNotions_ColumnSystems_Pf_tail_of_ssg
-- name    : Formalism.MainNotions.ColumnSystems.Pf.tail_of_ssg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T03:08:58.621484+00:00
-- url     : https://prove2.me/theorems/aed32496-537b-5cac-9548-29fe84a5f5a4
-- title:
--   Pf: tail of ssg
-- statement:
--   The Pf construction uses the tail of ssg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MultidegAdd.lean#L62-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MultidegAdd.lean#L62-L78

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
variable (C0 Cde CE1 CE2 : ℝ) (X : Loc) [NeZero X.m] (O : Type) [CommRing O] [IsDomain O] (w : O) (mm : ℝ) (n o : ℕ)
variable {C0 Cde CE1 CE2 X O w mm n o}

theorem Formalism.MainNotions.ColumnSystems.Pf.tail_of_ssg {e : ℕ} (he : e ∈ Finset.Ico 1 n) {τ : RHH O X} (h : τ ∈ SSe C0 Cde CE1 CE2 X O mm n o e) :
    (w ^ e) • τ ∈ tailSub C0 Cde CE1 CE2 X O w mm n o := by sorry
