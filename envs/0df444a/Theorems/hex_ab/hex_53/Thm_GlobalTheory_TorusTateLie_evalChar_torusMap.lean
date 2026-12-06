-- Prove2me | Theorems.hex_ab.hex_53.Thm_GlobalTheory_TorusTateLie_evalChar_torusMap
-- name    : GlobalTheory.TorusTateLie.evalChar_torusMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:52:12.913012+00:00
-- url     : https://prove2.me/theorems/ab53594d-7693-5f8e-b20b-768e89253375
-- title:
--   Torus Tate Lie: eval Char torus Map
-- statement:
--   The Torus Tate Lie construction uses the eval Char torus Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTorusLeLieSpan.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTorusLeLieSpan.lean#L33-L37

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

theorem GlobalTheory.TorusTateLie.evalChar_torusMap {X' : Type} [AddCommGroup X'] (φ : X →+ X') (χ : X)
    (w : specO O O ⟶ splitTorus (Sp O) X') :
    evalChar C χ (w ≫ torusMap (Sp O) φ) = evalChar C (φ χ) w := by sorry
