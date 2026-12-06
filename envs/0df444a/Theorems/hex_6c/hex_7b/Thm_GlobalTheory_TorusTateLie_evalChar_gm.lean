-- Prove2me | Theorems.hex_6c.hex_7b.Thm_GlobalTheory_TorusTateLie_evalChar_gm
-- name    : GlobalTheory.TorusTateLie.evalChar_gm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:51:48.304486+00:00
-- url     : https://prove2.me/theorems/6c7b4a0e-5018-571f-8d48-67c6b54e8785
-- title:
--   Torus Tate Lie: eval Char gm
-- statement:
--   The Torus Tate Lie construction uses the eval Char gm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTorusLeLieSpan.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTorusLeLieSpan.lean#L28-L31

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIsPowGrpSplitTorus
import Definitions.hex_f6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTorusLeLieSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.HTLat GlobalTheory.KernelNoTorsion GlobalTheory.HodgeTateTest GlobalTheory.PDiv GlobalTheory.SplitTorusPow
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorusTateLie
variable (C : Type) [Field C] {O : Type} [CommRing O] [Algebra O C] {X : Type} [AddCommGroup X]

theorem GlobalTheory.TorusTateLie.evalChar_gm (w : specO O O ⟶ GmO O) :
    (evalChar C (ULift.up (1 : ℤ)) w : C) = algebraMap O C (unitOf w : O) := by sorry
