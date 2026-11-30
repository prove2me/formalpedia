-- Prove2me | Theorems.hex_6e.hex_79.Thm_Formalism_MainNotions_product_first_zeroth_parts_AdmF_of
-- name    : Formalism.MainNotions.product_first_zeroth_parts.AdmF_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:53:38.423444+00:00
-- url     : https://prove2.me/theorems/6e795b87-86c6-5efb-9a98-c83d6a6f611e
-- title:
--   product first zeroth parts: Adm F of
-- statement:
--   The product first zeroth parts construction uses the Adm F of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1177-L1192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1177-L1192

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_c4.hex_f1.Thm_Formalism_MainNotions_TaylorLogMetric_AdmF_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.product_first_zeroth_parts.AdmF_of {eps : ℝ} (Fm : FamP eps) (C22 C₄ C₅ : ℝ) (h22 : TaylorLogMetric.ConclusionOnFamily Fm C22)
    (h59 : UnusedSlot33.ConclusionOnFamily Fm C₄ C₅)
    (hP : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), StandardLattice.Conclusion4p (Fm.D x i) (Fm.ex x hx i).lev)
    (hT : ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (i : Fm.Ix x) (u : (Fm.D x i).what₂.Word), IncidenceTransportConditions (Fm.D x i) u) :
    product_first_zeroth_parts.AdmF Fm := by sorry
