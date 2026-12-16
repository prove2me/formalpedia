-- Prove2me | Theorems.hex_64.hex_a1.Thm_GlobalTheory_VacScalar_class_mem
-- name    : GlobalTheory.VacScalar.class_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T12:55:21.539518+00:00
-- url     : https://prove2.me/theorems/64a11918-69f4-56ec-8f50-6f8199b1e0b3
-- title:
--   Vac Scalar: class mem
-- statement:
--   The Vac Scalar construction uses the class mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LatticeVacuumCombinationsDifferByScalar.lean#L195-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LatticeVacuumCombinationsDifferByScalar.lean#L195-L259

import Mathlib
import Definitions.hex_5e.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_QLev
import Definitions.hex_f0.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ProdDat
import Definitions.hex_f3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationDisjointPlacesCommuteVacua
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_32.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeVacuumCombinationsDifferByScalar
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option genSizeOfSpec false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.LocMod GlobalTheory.MiS ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Fam
open GlobalTheory GlobalTheory.VacScalar
open GlobalTheory.FinPl
variable {D : D7}

theorem GlobalTheory.VacScalar.class_mem (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (Λ : AddSubgroup (WO S T)) (P : WO S T → Prop)
    (hself : ∀ m ∈ Λ, ∀ m' ∈ Λ, ψ (symplO S T m m') = 1)
    (hann : ∀ x, P x → (∀ m ∈ Λ, ψ (symplO S T m x) = 1) → x ∈ Λ)
    (hPΛ : ∀ m ∈ Λ, P m) (hPsub : ∀ x y, P x → P y → P (x - y))
    (f q : WO S T → ℂ) (hq : ∀ m ∈ Λ, heisO ψ S T m f = q m • f) (hq0 : ∀ m ∈ Λ, q m ≠ 0)
    (U : Submodule ℂ (WO S T → ℂ)) (hU : ∀ m ∈ Λ, ∀ x ∈ U, heisO ψ S T m x ∈ U)
    {ι : Type} (s : Finset ι) (y : ι → WO S T) (c : ι → ℂ) (hy : ∀ i ∈ s, P (y i))
    (hsum : ∑ i ∈ s, c i • heisO ψ S T (y i) f ∈ U) :
    ∀ i ∈ s, ∑ j ∈ s with (QuotientAddGroup.mk (y j) : WO S T ⧸ Λ) = QuotientAddGroup.mk (y i),
      c j • heisO ψ S T (y j) f ∈ U := by sorry
