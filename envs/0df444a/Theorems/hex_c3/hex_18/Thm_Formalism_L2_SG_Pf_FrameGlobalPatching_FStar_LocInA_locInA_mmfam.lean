-- Prove2me | Theorems.hex_c3.hex_18.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_locInA_mmfam
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA.locInA_mmfam
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:34:53.633721+00:00
-- url     : https://prove2.me/theorems/c318f9b6-48e2-5ac2-8529-6f1f8927946b
-- title:
--   Loc In A: loc In A mmfam
-- statement:
--   The Loc In A construction uses the loc In A mmfam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarLocInA.lean#L143-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarLocInA.lean#L143-L151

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
variable {abelian₂ Lam' : Submodule M.L.O V} (hL : ∀ x, x ∈ Lam' ↔ e.symm x ∈ abelian₂)
include hL
include hiso
omit hL hiso

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA.locInA_mmfam {r : ℕ} (f f' : Fin (r + 1) → V) (T T' : F) :
    H.MMfam (⟨Lam', fun a => e (f a), fun b => e (f' b), T, T'⟩ : Loc.Term V M r) =
      fun i => e (H.MMfam (⟨abelian₂, f, f', T, T'⟩ : Loc.Term V M r) i) := by sorry
