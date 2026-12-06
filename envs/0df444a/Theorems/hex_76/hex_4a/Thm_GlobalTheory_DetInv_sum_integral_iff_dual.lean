-- Prove2me | Theorems.hex_76.hex_4a.Thm_GlobalTheory_DetInv_sum_integral_iff_dual
-- name    : GlobalTheory.DetInv.sum_integral_iff_dual
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:49:50.233717+00:00
-- url     : https://prove2.me/theorems/764a15ab-4227-5730-b8d5-15e032d16589
-- title:
--   Det Inv: sum integral iff dual
-- statement:
--   The Det Inv construction uses the sum integral iff dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateSandwichStarRep.lean#L19-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateSandwichStarRep.lean#L19-L41

import Mathlib
import Definitions.hex_f4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LieInj
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_fa.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichKernelRangeExact
import Definitions.hex_0a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonical
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_15.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSandwichStarRep
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.PDivGroup Matrix TensorProduct NumberField CategoryTheory
noncomputable section
open GlobalTheory GlobalTheory.DetInv
open GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta (epsTate epsEquiv epsPairing toO pairingO bQuot Realizes)

theorem GlobalTheory.DetInv.sum_integral_iff_dual {O C : Type} [CommRing O] [IsDomain O] [Field C] [Algebra O C]
    [IsFractionRing O C] {h n : ℕ} (F : Submodule O (Fin h → O))
    (hF : ∀ (d : O) (m : Fin h → O), d ≠ 0 → d • m ∈ F → m ∈ F) (f : Fin n → F) (w : Fin n → C) :
    (∀ k, ∑ i, w i * algebraMap O C ((f i : Fin h → O) k) ∈ (algebraMap O C).range) ↔
      ∀ y : Module.Dual O F, ∑ i, w i * algebraMap O C (y (f i)) ∈ (algebraMap O C).range := by sorry
