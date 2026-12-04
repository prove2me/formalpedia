-- Prove2me | Theorems.hex_7d.hex_ab.Thm_GlobalTheory_HolDict_Uniq_luMap_strict
-- name    : GlobalTheory.HolDict.Uniq.luMap_strict
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:37:37.708397+00:00
-- url     : https://prove2.me/theorems/7dabab4f-0b5e-5ada-bc9d-f251bd53aee2
-- title:
--   Uniq: lu Map strict
-- statement:
--   The Uniq construction uses the lu Map strict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicTypeEqZeroOfTorusLawAtOne.lean#L57-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicTypeEqZeroOfTorusLawAtOne.lean#L57-L102

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_f9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGramSchmidtIndefiniteHermitianFrames
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegativeFrameDomainProductOpenPreconnectedStable
import Definitions.hex_6d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusLawOfKilled
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_3d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicTypeEqZeroOfTorusLawAtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.Uniq
open Filter Topology
variable {n : ℕ} {ι : Type} [Fintype ι]

theorem GlobalTheory.HolDict.Uniq.luMap_strict : HasStrictFDerivAt (luMap : (ι → Fin n → Fin n → ℂ) → _) (ContinuousLinearMap.id ℂ _) 0 := by sorry
