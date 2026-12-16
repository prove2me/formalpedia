-- Prove2me | Theorems.hex_8b.hex_15.Thm_GlobalTheory_Mum_TensAct_act_ring
-- name    : GlobalTheory.Mum.TensAct.act_ring
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:23:09.750611+00:00
-- url     : https://prove2.me/theorems/8b15bfef-e8e5-5cb2-9e46-a04bdbb2952d
-- title:
--   Tens Act: act ring
-- statement:
--   The Tens Act construction uses the act ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordTensorDataMatrixActionRingHomProperties.lean#L92-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordTensorDataMatrixActionRingHomProperties.lean#L92-L95

import Mathlib
import Definitions.hex_d7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvTranspose
import Definitions.hex_21.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordTensorDataMatrixActionRingHomProperties
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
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
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.TensAct
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} {r : ℕ} {W : Matrix (Fin r) (Fin r) ℤ}

theorem GlobalTheory.Mum.TensAct.act_ring : ∀ (R : Type) [CommRing R] [IsDomain R] (D D' : DegPre R) {r : ℕ} (W : Matrix (Fin r) (Fin r) ℤ)
    (T : Tens D D' W), (∀ a, IsMonHom (T.act a)) ∧ T.act 1 = 𝟙 _ ∧ (∀ a b, T.act (a * b) = T.act b ≫ T.act a) ∧
      ∀ a b, T.act (a + b) = padd D'.P.A (T.act a) (T.act b) := by sorry
