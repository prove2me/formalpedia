-- Prove2me | Theorems.hex_71.hex_90.Thm_Formalism_L2_linkEta_of_plain
-- name    : Formalism.L2.linkEta_of_plain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:46:29.197534+00:00
-- url     : https://prove2.me/theorems/71908b00-e899-5281-83b2-cf23cfa0c5b0
-- title:
--   L2: link Eta of plain
-- statement:
--   The L2 construction uses the link Eta of plain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverFP.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverFP.lean#L21-L25

import Definitions.hex_56.hex_38.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStdB
import Definitions.hex_3e.hex_75.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverF
import Definitions.hex_a0.hex_12.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverFP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open Formalism Formalism.L2

theorem Formalism.L2.linkEta_of_plain {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (hP : HeckeStdPlain)
    (h : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ∃ (M : MtFam (Fm.D x i)) (T : NormalizedLocalCompatibility (Fm.D x i) M),
      HeckeTied (Fm.D x i) M ∧ SplitEx (Fm.D x i)) :
    Formalism.MainNotions.LinkEta Fm := by sorry
