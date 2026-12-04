-- Prove2me | Theorems.hex_8a.hex_81.Thm_GlobalTheory_RegSch_projS_of_invariant
-- name    : GlobalTheory.RegSch.projS_of_invariant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:35:19.040345+00:00
-- url     : https://prove2.me/theorems/8a8120ba-5d3d-55eb-90bc-8d6cb96cd303
-- title:
--   Reg Sch: proj S of invariant
-- statement:
--   The Reg Sch construction uses the proj S of invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/SphericalEisensteinSeriesOnGroup.lean#L114-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/SphericalEisensteinSeriesOnGroup.lean#L114-L118

import Mathlib
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RegularisedSiegelWeilFirstTerm
import Definitions.hex_f7.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitarySchrodinger_b1606ba69d90bc85
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch
variable {D : D7}
variable {n : ℕ}

theorem GlobalTheory.RegSch.projS_of_invariant {T : HSp D} {K : Subgroup (GA D T)} (ν : Measure K) [IsProbabilityMeasure ν]
    {Φ : Mx D T.rank n → ℂ} (h : ∀ k ∈ K, ∀ x : Mx D T.rank n, Φ (mt T k ⬝ x) = Φ x) : projS ν Φ = Φ := by sorry
