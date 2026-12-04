-- Prove2me | Theorems.hex_a7.hex_73.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_isGeneric_map
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA.isGeneric_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:36:09.623854+00:00
-- url     : https://prove2.me/theorems/a7737389-d82c-5ed4-9e66-cd4698d0f0a5
-- title:
--   Loc In A: is Generic map
-- statement:
--   The Loc In A construction uses the is Generic map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarLocInA.lean#L153-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarLocInA.lean#L153-L176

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

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA.isGeneric_map {r : ℕ} (f f' : Fin (r + 1) → V) (T T' : F)
    (h : H.IsGeneric (⟨abelian₂, f, f', T, T'⟩ : Loc.Term V M r)) :
    H.IsGeneric (⟨Lam', fun a => e (f a), fun b => e (f' b), T, T'⟩ : Loc.Term V M r) := by sorry
