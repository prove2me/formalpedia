-- Prove2me | Theorems.hex_5f.hex_a4.Thm_GlobalTheory_HeckeStdBase_root_int
-- name    : GlobalTheory.HeckeStdBase.root_int
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:23:57.066031+00:00
-- url     : https://prove2.me/theorems/5fa4de82-2ff0-5c6d-b2ca-c1ad7a22debc
-- title:
--   Hecke Std Base: root int
-- statement:
--   The Hecke Std Base construction uses the root int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeStandardFactsOnLocalisationBase.lean#L205-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeStandardFactsOnLocalisationBase.lean#L205-L260

import Mathlib
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_b8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeStandardFactsOnLocalisationBase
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
variable {D : D7}
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.HeckeStdBase.root_int (M : MtFam D) (C : NChoice D) (hR : HeckeLift0 (mt0 M) C.Q) (hP : HeckeStdPlain) (hG : GenHyp M C.Q)
    (hsp : ∀ v : PlE D.host, IsSplitPl D.host v → ∃ (s : SplitPlace D.host.E) (ϖ : s.v.adicCompletion (maximalRealSubfield D.host.E)),
      IsConjPl D.host v s.w ∧ IsUnif D.host.E s.v ϖ)
    (j : ℕ) (w : D.what₂.places.Pl) (v : PlE D.host) (k : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
    (hg : GenAt0 D.host (D.what₂.places.resChar w) (C.Q w) v k) (ρ : ℂ)
    (hρ : (@LinearMap.charpoly D.what₂.LL _ _ _ _ (Module.Free.of_divisionRing _ _) (finite_MtL D.what₂ _ j)
      (hLC (mt0 M) C.Q hR j w v k)).map D.what₂.embLL |>.IsRoot ρ) :
    ∃ d : ℕ, ¬ D.what₂.places.resChar w ∣ d ∧ IsIntegral ℤ ((d : ℂ) * ρ) := by sorry
