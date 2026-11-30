-- Prove2me | Theorems.hex_6b.hex_08.Thm_GlobalTheory_FramePull_lin_one_down
-- name    : GlobalTheory.FramePull.lin_one_down
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:15:22.327245+00:00
-- url     : https://prove2.me/theorems/6b087876-a8bb-4dc5-9a8d-15b670972cfe
-- title:
--   Frame Pull: lin one down
-- statement:
--   The Frame Pull construction uses the lin one down property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SectionFramesMoveToCoverAndRingExtension.lean#L250-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SectionFramesMoveToCoverAndRingExtension.lean#L250-L261

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_b1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionFramesMoveToCoverAndRingExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.FramePull
open GlobalTheory.ConstFam
variable {S Z : Scheme.{0}} {G₀ : Over S} {G : Over Z} {L₀ : LB G₀.left} {L : LB G.left} {F : G.left ⟶ G₀.left}
  {π : Z ⟶ S} {N : ℕ}
variable {w : LB.Iso L (L₀.pull F)}

theorem GlobalTheory.FramePull.lin_one_down (hL₀ : L₀.IsLB) {T T' : Over Z} {T₀ T₀' : Over S} {h : T' ⟶ T} {h₀ : T₀' ⟶ T₀}
    {Φ : (T ⊗ G).left ⟶ (T₀ ⊗ G₀).left} {Φ' : (T' ⊗ G).left ⟶ (T₀' ⊗ G₀).left}
    (hc : Φ' ≫ (h₀ ▷ G₀).left = (h ▷ G).left ≫ Φ) {b : LB.Sec (LPow G L (N : ℤ) T)}
    {b₀ : LB.Sec (LPow G₀ L₀ (N : ℤ) T₀)} (hb : TransportedAlt w Φ b b₀)
    {s : LB.Sec (LPow G L (N : ℤ) T')} {s₀ : LB.Sec (LPow G₀ L₀ (N : ℤ) T₀')} (hs : TransportedAlt w Φ' s s₀)
    (H : Lin G₀ L₀ N h₀ (fun _ : Fin 1 => b₀) (fun _ => 1) s₀) : Lin G L N h (fun _ : Fin 1 => b) (fun _ => 1) s := by sorry
