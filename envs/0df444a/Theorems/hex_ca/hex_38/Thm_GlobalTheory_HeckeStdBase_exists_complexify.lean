-- Prove2me | Theorems.hex_ca.hex_38.Thm_GlobalTheory_HeckeStdBase_exists_complexify
-- name    : GlobalTheory.HeckeStdBase.exists_complexify
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:30:14.092168+00:00
-- url     : https://prove2.me/theorems/ca38b484-75dd-5e0e-a7d7-b3241f1eb87c
-- title:
--   Hecke Std Base: exists complexify
-- statement:
--   The Hecke Std Base construction uses the exists complexify property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeStandardFactsOnLocalisationBase.lean#L118-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeStandardFactsOnLocalisationBase.lean#L118-L148

import Mathlib
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_b8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeStandardFactsOnLocalisationBase
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
noncomputable section
open GlobalTheory GlobalTheory.HeckeStdBase

theorem GlobalTheory.HeckeStdBase.exists_complexify {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E] [Module.Finite K E]
    {F : Type} [AddCommGroup F] [Module ℂ F] [Module.Finite ℂ F] (φ : K →+* ℂ) (j : E →ₛₗ[φ] F)
    (hj : LinearIndependent ℂ (fun i => j (Module.Free.chooseBasis K E i)) ∧
      Submodule.span ℂ (Set.range fun i => j (Module.Free.chooseBasis K E i)) = ⊤)
    (T : Module.End K E) :
    ∃ (TC : Module.End ℂ F) (b' : Module.Basis (Module.Free.ChooseBasisIndex K E) ℂ F),
      (∀ i, b' i = j (Module.Free.chooseBasis K E i)) ∧ (∀ x, TC (j x) = j (T x)) ∧ TC.charpoly = T.charpoly.map φ := by sorry
