-- Prove2me | Theorems.hex_b9.hex_cd.Thm_Formalism_MainNotions_Pf14_ordMax_rest
-- name    : Formalism.MainNotions.Pf14.ordMax_rest
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:34:08.007432+00:00
-- url     : https://prove2.me/theorems/b9cd83f7-f612-54fe-8542-10fb732980df
-- title:
--   Pf14: ord Max rest
-- statement:
--   The Pf14 construction uses the ord Max rest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/OrdMaxRest.lean#L41-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/OrdMaxRest.lean#L41-L89

import Definitions.hex_cc.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgeLatticeAdaptedBasis
import Definitions.hex_36.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_RestCloudOfX
import Definitions.hex_66.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_OrdMaxRest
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning MvPolynomial

theorem Formalism.MainNotions.Pf14.ordMax_rest {n' m : ℕ} (hm : 2 ≤ m) {TT : Finset (Fin n')} {aT bT : Fin n' → ℤ} {cpp c0 : ℕ} {a : ℝ}
    {lam0 : Fin n' → Fin (m + 1) → ℤ} (hW : tableLineDegreeFive.WeightHyp TT aT bT cpp c0 a lam0) (r : ℕ) :
    ordMax r (restW TT lam0) ≤ ((r * TT.card * c0 + 2 * r * n' * cpp : ℕ) : ℤ) := by sorry
