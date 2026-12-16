-- Prove2me | Theorems.hex_4a.hex_c3.Thm_GlobalTheory_T_isSymmetricFrame_pullbackMumfordFrameGaloisTwist
-- name    : GlobalTheory.T.isSymmetricFrame_pullbackMumfordFrameGaloisTwist
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:22:06.785876+00:00
-- url     : https://prove2.me/theorems/4ac39256-b908-5fed-8361-8d1ceae07d91
-- title:
--   T: is Symmetric Frame pullback Mumford Frame Galois Twist
-- statement:
--   The T construction uses the is Symmetric Frame pullback Mumford Frame Galois Twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSymmetricFramePullbackMumfordFrameGaloisTwistStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSymmetricFramePullbackMumfordFrameGaloisTwistStatement.lean#L10-L11

import Mathlib
import Definitions.hex_c8.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymmetricFramePullbackMumfordFrameGaloisTwist
import Definitions.hex_14.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenCastIsGen
import Definitions.hex_eb.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymmetricFramePullbackMumfordFrameGaloisTwistStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.Conj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isSymmetricFrame_pullbackMumfordFrameGaloisTwist : ∀ (R : Type) [CommRing R] [IsDomain R] (D : DegPre R) (N : ℕ) (τ : Kb R →ₐ[FractionRing R] Kb R) (p p₀ : QkPt D (Kb R) N) (h : QkExt τ.toRingHom p p₀) (w : GlobalTheory.UT.Frm D (Kb R) N p.g.b), GlobalTheory.UT.TXFrame N p w → GlobalTheory.UT.TXFrame N p₀ (frTw D τ h w) := by sorry
