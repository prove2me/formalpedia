-- Prove2me | Theorems.hex_74.hex_11.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_column_lemma_one_family
-- name    : Formalism.MainNotions.ZetaZeroFreeRegion.column_lemma_one_family
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:10:14.501134+00:00
-- url     : https://prove2.me/theorems/7411b311-bf0e-5838-83b0-c5fff253cc68
-- title:
--   Zeta Zero Free Region: column lemma one family
-- statement:
--   The Zeta Zero Free Region construction uses the column lemma one family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L20-L25

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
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

theorem Formalism.MainNotions.ZetaZeroFreeRegion.column_lemma_one_family (Fm : DFamP) (ε0 C₄ C₅ : ℝ)
    (h : ∀ ε h0 h1, UnusedSlot33.ConclusionOnFamily (Fm ε h0 h1) C₄ C₅) : ZetaZeroFreeRegion.FamilyLemmaOneOne Fm ε0 := by sorry
