-- Prove2me | Theorems.hex_84.hex_03.Thm_GlobalTheory_HeckeSplitAll_exists_mem_grpH
-- name    : GlobalTheory.HeckeSplitAll.exists_mem_grpH
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:18:31.731224+00:00
-- url     : https://prove2.me/theorems/84030952-bd66-5472-9020-5668c0150425
-- title:
--   Hecke Split All: exists mem grp H
-- statement:
--   The Hecke Split All construction uses the exists mem grp H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemClosureHeckeSplitCongruenceOfFinPartOne.lean#L304-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemClosureHeckeSplitCongruenceOfFinPartOne.lean#L304-L363

import Mathlib
import Definitions.hex_e4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLoc
import Definitions.hex_ac.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinsetNormOne
import Definitions.hex_62.hex_fb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FiniteAdeleSndAlgebraMap
import Definitions.hex_25.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitChar
import Definitions.hex_57.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemClosureHeckeSplitCongruenceOfFinPartOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Topology Filter
open Formalism.IndefR.Fin.U1 GlobalTheory.HeckeSplitAll.Approx
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckeSplitAll
variable {D : D7}

theorem GlobalTheory.HeckeSplitAll.exists_mem_grpH (N : ℕ) (hN : N ≠ 0) (δ : 𝓞 D.host.E) (Δ : 𝓞 D.host.F)
    (hδ : D.sp.cm.sig (δ : D.host.E) = -δ) (hδ0 : (δ : D.host.E) ≠ 0)
    (hΔ : algebraMap D.host.F D.host.E Δ = δ * δ) (α β : D.host.F) (hn : α * α - Δ * (β * β) ≠ 0)
    (T : Finset (HeightOneSpectrum (𝓞 D.host.F))) (hg : ∀ v ∉ T, GoodAt N (Δ : D.host.F) α β v)
    (hT : ∀ v ∈ T, ∃ e, IsSplitIdem D e ∧ e + cA D e = algebraMap (AF D.host.F) (AE D) (epv v)) :
    ∃ g ∈ grpH D N,
      (g : AE D) = pt (δ : D.host.E) (pairA D.host.F (algebraMap _ _ α) 1) (pairA D.host.F (algebraMap _ _ β) 0) ∧
      ((g⁻¹ : (AE D)ˣ) : AE D) =
        pt (δ : D.host.E) (pairA D.host.F (algebraMap _ _ (α / (α * α - Δ * (β * β)))) 1)
          (pairA D.host.F (algebraMap _ _ (-β / (α * α - Δ * (β * β)))) 0) := by sorry
