-- Prove2me | Theorems.hex_7c.hex_19.Thm_GlobalTheory_SplitCharTrivial_tendsto_rfA
-- name    : GlobalTheory.SplitCharTrivial.tendsto_rfA
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:40:43.523178+00:00
-- url     : https://prove2.me/theorems/7c196a8f-fcba-505e-8c25-dc2c891da659
-- title:
--   Split Char Trivial: tendsto rf A
-- statement:
--   The Split Char Trivial construction uses the tendsto rf A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdelicCharacterTrivialRatAndSplit.lean#L445-L451
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdelicCharacterTrivialRatAndSplit.lean#L445-L451

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_25.hex_37.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRepSuppSplit
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_e1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TendstoSmulZeroOfCompact
import Definitions.hex_bf.hex_21.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitaryAdelicDecompositionSplitSupport
import Definitions.hex_b2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryMatrixEqProdQuasiReflections
import Definitions.hex_10.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NormOneApproximationAtLevelPrimes
import Definitions.hex_a4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryQuasiReflectionLaws
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitCharTrivial
open Filter Topology
open scoped TensorProduct Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IdemModTwo GlobalTheory.Member GlobalTheory.UnRep GlobalTheory.UnitarySplit
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V : HSp D} {P : Matrix (Fin V.rank) (Fin V.rank) D.host.E} (hP : P * P = P)
  (hJ : Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) P * V.gram = V.gram * P)

theorem GlobalTheory.SplitCharTrivial.tendsto_rfA {a : ℕ → Formalism.L2.Theta.AE D} (ha : ∀ k, a k * cA D (a k) = 1) {a₀ : Formalism.L2.Theta.AE D}
    (ha₀ : a₀ * cA D a₀ = 1) (h : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun k => rfA hP hJ (a k) (ha k)) atTop (𝓝 (rfA hP hJ a₀ ha₀)) := by sorry
