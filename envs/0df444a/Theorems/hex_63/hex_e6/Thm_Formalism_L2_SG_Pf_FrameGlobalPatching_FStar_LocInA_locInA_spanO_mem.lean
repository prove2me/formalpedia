-- Prove2me | Theorems.hex_63.hex_e6.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_locInA_spanO_mem
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA.locInA_spanO_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:34:52.519511+00:00
-- url     : https://prove2.me/theorems/63e624b9-606b-54fe-bc76-6358d7a5dbf7
-- title:
--   Loc In A: loc In A span O mem
-- statement:
--   The Loc In A construction uses the loc In A span O mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarLocInA.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarLocInA.lean#L40-L48

import Mathlib
import Definitions.hex_54.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfD
import Definitions.hex_6b.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLocInA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism.MainNotions.S Formalism.L2.SG.Pf.ScalarFramePf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : Loc.HermSp M V)
variable (e : V ≃ₗ[E] V) (hiso : ∀ v w, H.h (e v) (e w) = H.h v w)

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA.locInA_spanO_mem {ι : Type} (v : ι → V) {x : V}
    (hx : x ∈ Submodule.span M.L.O (Set.range v)) : e x ∈ Submodule.span M.L.O (Set.range fun i => e (v i)) := by sorry
