-- Prove2me | Theorems.hex_73.hex_58.Thm_GlobalTheory_Mum_Conj_txFrame_frTw
-- name    : GlobalTheory.Mum.Conj.txFrame_frTw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:38:02.182468+00:00
-- url     : https://prove2.me/theorems/7358e4af-4a60-5ce8-9fb9-cfc49f1de972
-- title:
--   Conj: tx Frame fr Tw
-- statement:
--   The Conj construction uses the tx Frame fr Tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSymmetricFramePullbackMumfordFrameGaloisTwist.lean#L32-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSymmetricFramePullbackMumfordFrameGaloisTwist.lean#L32-L65

import Definitions.hex_14.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenCastIsGen
import Definitions.hex_c8.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymmetricFramePullbackMumfordFrameGaloisTwist
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.Conj
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Conj

theorem GlobalTheory.Mum.Conj.txFrame_frTw (R : Type) [CommRing R] [IsDomain R] (D : DegPre R) (N : ℕ)
    (τ : Kb R →ₐ[FractionRing R] Kb R) (p p₀ : QkPt D (Kb R) N) (h : QkExt τ.toRingHom p p₀)
    (w : GlobalTheory.UT.Frm D (Kb R) N p.g.b) : GlobalTheory.UT.TXFrame N p w → GlobalTheory.UT.TXFrame N p₀ (frTw D τ h w) := by sorry
