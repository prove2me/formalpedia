-- Prove2me | Theorems.hex_bb.hex_d6.Thm_Formalism_MainNotions_Pf14_Ar_add
-- name    : Formalism.MainNotions.Pf14.Ar_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T09:41:57.115053+00:00
-- url     : https://prove2.me/theorems/bbd68767-0337-48d7-a17a-65d537c11096
-- title:
--   Pf14: Ar add
-- statement:
--   The Pf14 construction uses the Ar add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgeLatticeMulOfWeightSum.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgeLatticeMulOfWeightSum.lean#L18-L21

import Definitions.hex_fe.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ScaleNegMono
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_2b.hex_3e.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgeLatticeMulOfWeightSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial

theorem Formalism.MainNotions.Pf14.Ar_add {n' m : ℕ} (r : ℕ) (lam mu : Fin n' → Fin (m + 1) → ℤ) :
    Ar r (lam + mu) = Ar r lam + Ar r mu := by sorry
