-- Prove2me | Theorems.hex_89.hex_39.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_sendsTo_trans
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA.sendsTo_trans
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:11:15.555913+00:00
-- url     : https://prove2.me/theorems/8939c0ac-3648-53d3-89a8-ddf57d6da453
-- title:
--   Loc In A: sends To trans
-- statement:
--   The Loc In A construction uses the sends To trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarLocInA.lean#L322-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarLocInA.lean#L322-L332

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
variable {r : ℕ} (t₁ : Loc.Term V M r) {f₂' f₃' : Fin (r + 1) → V} (hf : ∀ a, e (t₁.f a) = t₁.f a)
  (hf' : ∀ b, e (f₂' b) = f₃' b) (hX : ∀ v ∈ H.perp (H.X t₁.f), e v - v ∈ H.X t₁.f)
include hiso

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA.sendsTo_trans (φ' : H.Wb t₁.f' ≃ₗ[E] H.Wb f₂') (c₁ c₂ : E) (v₁ v₂ : V)
    (h : H.SendsTo φ'.toLinearMap c₁ c₂ v₁ v₂) :
    H.SendsTo (φ'.trans (qE H e hiso hf')).toLinearMap c₁ c₂ v₁ (e v₂) := by sorry
