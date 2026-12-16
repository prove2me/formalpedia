-- Prove2me | Theorems.hex_57.hex_09.Thm_GlobalTheory_MiTop_Scale_nat_mul_int
-- name    : GlobalTheory.MiTop.Scale.nat_mul_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:07:38.733325+00:00
-- url     : https://prove2.me/theorems/5709b4ff-9040-52e5-9312-7363aa4ff55e
-- title:
--   Scale: nat mul int
-- statement:
--   The Scale construction uses the nat mul int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/IntOfKeeps.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/IntOfKeeps.lean#L23-L24

import Mathlib
import Definitions.hex_27.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MemLineIff
import Definitions.hex_53.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IncAdjYZeroMulVec
import Definitions.hex_6e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeHyperbolicLineIdealsAtPlace
import Definitions.hex_55.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNatMulSelfDualLatticeAtPlaceIntegral
import Definitions.hex_c2.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeAtPlaceSmulIntegralMem
import Definitions.hex_fc.hex_55.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntOfKeeps
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Matrix ValuativeRel IsLocalRing
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl GlobalTheory.FinPlLoc GlobalTheory.IwaPlace NumberField Filter
open GlobalTheory.GoodPos
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.MiTop GlobalTheory.MiTop.Scale
variable {D : D7}

theorem GlobalTheory.MiTop.Scale.nat_mul_int {x : Pl D} (m : ℕ) {b : AE D} (hb : b ∈ intAt D (· = x)) : (m : AE D) * b ∈ intAt D (· = x) := by sorry
