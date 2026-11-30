-- Prove2me | Theorems.hex_ad.hex_59.Thm_GlobalTheory_IndefiniteRowSideFullHecke_KappaLatticeEvaluation_mem_latIn
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.KappaLatticeEvaluation.mem_latIn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:07:05.731567+00:00
-- url     : https://prove2.me/theorems/ad59f6af-ff32-59d3-8490-d9a0376a0134
-- title:
--   Kappa Lattice Evaluation: mem lat In
-- statement:
--   The Kappa Lattice Evaluation construction uses the mem lat In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/KappaLatticeEvaluation.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/KappaLatticeEvaluation.lean#L20-L29

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_6c.hex_b2.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_KaSmallNonpos
import Definitions.hex_62.hex_f4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_KappaLatticeEvaluation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.KappaLatticeEvaluation
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
variable {K : Type} [Field K] [NumberField K] {R : Type} [CommRing R] [Algebra K R] [Algebra (𝓞 K) R]
  [IsScalarTower (𝓞 K) K R]

theorem GlobalTheory.IndefiniteRowSideFullHecke.KappaLatticeEvaluation.mem_latIn (C : Submodule K R) (Vs : HeightOneSpectrum (𝓞 K) → Set (R → EReal))
    (hV : ∀ la, ∀ v ∈ Vs la, IsVal la v) (f : R) :
    f ∈ latIn C Vs hV ↔ f ∈ C ∧ ∀ la, ∀ v ∈ Vs la, 0 ≤ v f := by sorry
