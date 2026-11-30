-- Prove2me | Theorems.hex_a0.hex_a1.Thm_Formalism_L2_SG_LocVolKap_glob_diff
-- name    : Formalism.L2.SG.LocVolKap.glob_diff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:31:30.548007+00:00
-- url     : https://prove2.me/theorems/a0a1da52-381b-5873-8492-8c94a4e42f5d
-- title:
--   Loc Vol Kap: glob diff
-- statement:
--   The Loc Vol Kap construction uses the glob diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolKap.lean#L385-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolKap.lean#L385-L389

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_2a.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolKap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocVolKap
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.HidaSetting
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism.BasicNotions
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.LocVolKap.glob_diff {R : Type} [CommRing R] {n : ℕ} (A Ai A'i : Matrix (Fin n) (Fin n) R) (h : A * Ai = 1)
    (z z' z0 : Fin n → R) :
    (A * A'i) *ᵥ z' - z = A *ᵥ ((A'i *ᵥ z' - z0) - (Ai *ᵥ z - z0)) := by sorry
