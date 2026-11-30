-- Prove2me | Theorems.hex_9b.hex_8e.Thm_GlobalTheory_KvalAgree_applyAt0_eq_sum
-- name    : GlobalTheory.KvalAgree.applyAt0_eq_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:50:41.607675+00:00
-- url     : https://prove2.me/theorems/9b8e5e68-5469-5b7c-9b44-37b95fca4648
-- title:
--   Kval Agree: apply At0 eq sum
-- statement:
--   The Kval Agree construction uses the apply At0 eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CoeffApplyDPIvOfKvalGe.lean#L124-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CoeffApplyDPIvOfKvalGe.lean#L124-L133

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_05.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffApplyDPIvOfKvalGe
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
noncomputable section
open GlobalTheory GlobalTheory.KvalAgree
open Formalism.L2.G.Pend (k0ToC)
variable {Lt : Type} [Fintype Lt] [DecidableEq Lt] {N0 N1 : ℕ} {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.KvalAgree.applyAt0_eq_sum (Th : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[p]) (P : MvPolynomial (product_zeroth_first_parts.XZ Lt N0 N1) ℤ)
    (S : Finset (product_zeroth_first_parts.XZ Lt N0 N1 →₀ ℕ)) (hS : P.support ⊆ S) :
    product_zeroth_first_parts.applyAt0 N0 N1 p Th P = ∑ μ ∈ S, MvPolynomial.monomial (Finsupp.sumFinsuppEquivProdFinsupp μ).1
      (((MvPolynomial.coeff μ P : ℤ) : ℂ_[p]) *
        ((Finsupp.sumFinsuppEquivProdFinsupp μ).2.prod fun _ n => (n.factorial : ℂ_[p])) *
        MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp μ).2 Th) := by sorry
