-- Prove2me | Theorems.hex_9b.hex_7e.Thm_GlobalTheory_FinPl_PlacesTest_sb_of_reps
-- name    : GlobalTheory.FinPl.PlacesTest.sb_of_reps
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T02:54:33.491437+00:00
-- url     : https://prove2.me/theorems/9b7e0081-c067-579c-9064-5508c84061b5
-- title:
--   Places Test: sb of reps
-- statement:
--   The Places Test construction uses the sb of reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/FiniteOfPlaces.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/FiniteOfPlaces.lean#L58-L61

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_af.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSingleAt
import Definitions.hex_ab.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InfinitelyManySplitPlaces
import Definitions.hex_8d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNatEqMul
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyIncAMulMemIntAt
import Definitions.hex_72.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLinkMapAdditiveRationalEquivariant
import Definitions.hex_0d.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteOfPlaces
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing Filter
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.PlacesTest
variable {D : D7}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {ι : Type}
variable {p : ι → SplitPt D k} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {α : ∀ i, Frame (p i) S n'} {β : ∀ i, Frame (p i) T n} {LS : Lat S} {LT : Lat T}

theorem GlobalTheory.FinPl.PlacesTest.sb_of_reps {Ψ : ι → Matrix n n' k → ℂ} {i : ι} {I : List ι} {P : Pl D → Prop} {c : WO S T →₀ ℂ}
    (h : Reps ψ α β LS LT Ψ (i :: I) P c) : Ψ i ∈ SB (Matrix n n' k) ∧ IsSelfDualC S LS ∧ IsSelfDualC T LT := by sorry
