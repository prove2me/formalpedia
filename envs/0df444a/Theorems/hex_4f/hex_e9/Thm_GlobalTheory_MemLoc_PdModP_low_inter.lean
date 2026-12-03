-- Prove2me | Theorems.hex_4f.hex_e9.Thm_GlobalTheory_MemLoc_PdModP_low_inter
-- name    : GlobalTheory.MemLoc.PdModP.low_inter
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T07:41:05.232157+00:00
-- url     : https://prove2.me/theorems/4fe98b94-ca59-5388-bf56-c6452f2f1fef
-- title:
--   Pd Mod P: low inter
-- statement:
--   The Pd Mod P construction uses the low inter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AcrisDivisibleOfKernelPowers.lean#L49-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AcrisDivisibleOfKernelPowers.lean#L49-L81

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_3d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisMembershipSpanIff
import Definitions.hex_e6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfForallXiPowDvd
import Definitions.hex_c8.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KerThetaLocalizedEqSpanFontaineXiElement
import Definitions.hex_46.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompatibleRootsOfUnityAndTiltPadic
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_e7.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsMore
import Definitions.hex_b9.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisDivisibleOfKernelPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.PdModP
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
variable (hu : ∀ n : ℕ, IsUnit ((n.factorial : ℕ) : A)) (ξ : R) (γ : ℕ → A)
  (hγ : ∀ n : ℕ, ((n.factorial : ℕ) : A) * γ n = algebraMap R A ξ ^ n)
include hu hγ

theorem GlobalTheory.MemLoc.PdModP.low_inter (hreg : ∀ y : A, algebraMap R A ξ * y = 0 → y = 0)
    (hsat : ∀ a : R, algebraMap R A ξ ∣ algebraMap R A a → ξ ∣ a) (N : ℕ) :
    ∀ s ∈ low R γ N, algebraMap R A ξ ^ N ∣ s → ∃ c : R, s = c • ((N : A) * γ N) := by sorry
