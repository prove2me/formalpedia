-- Prove2me | Theorems.hex_66.hex_b6.Thm_GlobalTheory_LatBC_of_basis
-- name    : GlobalTheory.LatBC.of_basis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:38:54.782947+00:00
-- url     : https://prove2.me/theorems/66b656ca-3bb6-53f3-a560-bcd4b2153803
-- title:
--   Lat BC: of basis
-- statement:
--   The Lat BC construction uses the of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinIndMapRangeField.lean#L122-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinIndMapRangeField.lean#L122-L144

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_61.hex_5d.Def_Formalism_SatakeDualWeyl_DualWeylRepApply
import Definitions.hex_46.hex_19.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealLocalDeltaNabla
import Definitions.hex_de.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinIndMapRangeField
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
open GlobalTheory GlobalTheory.LatBC

theorem GlobalTheory.LatBC.of_basis {O K M M' P : Type} [CommRing O] [IsDomain O] [Field K] [AddCommGroup M] [Module O M]
    [AddCommGroup M'] [Module K M'] (φ : O →+* K) (hφ : Function.Injective φ) (f : M →ₛₗ[φ] M')
    (BO : Module.Basis P O M) (BK : Module.Basis P K M') (h : ∀ p, f (BO p) = BK p) :
    Function.Injective f ∧
      (∀ (n : ℕ) (x : Fin n → M), LinearIndependent O x → LinearIndependent K fun a => f (x a)) ∧
      Submodule.span K (Set.range f) = ⊤ := by sorry
