-- Prove2me | Theorems.hex_7a.hex_e8.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Link1F_of_count
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Link1F_of_count
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:12:38.482515+00:00
-- url     : https://prove2.me/theorems/7ae88748-d7bd-56c0-aacb-726b64a8fa91
-- title:
--   Trace Integrality: Link1 F of count
-- statement:
--   The Trace Integrality construction uses the Link1 F of count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLinks.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLinks.lean#L12-L17

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Definitions.hex_b0.hex_f6.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLinks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Link1F_of_count
    (h : ∀ (eps : ℝ) (Fm : Formalism.MainNotions.FamP eps), (∀ (x : ℝ) (i : Fm.Ix x), Formalism.L2.Herm.FullTied (Fm.D x i)) →
      Transference → ∃ C₀ : ℝ, 2 ≤ C₀ ∧ Formalism.MainNotions.flipTwoThree.MsCountF Fm C₀) : Link1F := by sorry
