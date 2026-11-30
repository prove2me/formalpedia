-- Prove2me | Theorems.hex_9f.hex_97.Thm_Formalism_MainNotions_SelectionLemmas_Pf_Kcol_supported
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.Kcol_supported
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:41:38.702882+00:00
-- url     : https://prove2.me/theorems/9f97f046-9dfe-51fe-9d05-6957e3feffbb
-- title:
--   Pf: Kcol supported
-- statement:
--   The Pf construction uses the Kcol supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/PsiCutSupported.lean#L165-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/PsiCutSupported.lean#L165-L191

import Definitions.hex_5c.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_KillOfEmpty
import Definitions.hex_29.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NegDminusLeMu
import Definitions.hex_8f.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_PsiCutSupported
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {R : Type} [CommRing R] {N r : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.Kcol_supported (ν : Fin (N + 1) → Fin r → ℤ) (c : ℤ) :
    ∀ j ≤ N, ∀ J, Kcol R ν c j J ∈ supported R {v : Fin N × Fin r | v.1.val < j} := by sorry
