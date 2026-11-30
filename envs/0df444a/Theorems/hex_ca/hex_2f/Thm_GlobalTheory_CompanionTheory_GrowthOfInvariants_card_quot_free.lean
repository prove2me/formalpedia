-- Prove2me | Theorems.hex_ca.hex_2f.Thm_GlobalTheory_CompanionTheory_GrowthOfInvariants_card_quot_free
-- name    : GlobalTheory.CompanionTheory.GrowthOfInvariants.card_quot_free
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:27:38.886892+00:00
-- url     : https://prove2.me/theorems/ca2faf95-2f92-46be-9ebf-2dbd7744a38e
-- title:
--   Growth Of Invariants: card quot free
-- statement:
--   The Growth Of Invariants construction uses the card quot free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/GrowthGaloisInvariantsModPrimePowerLattice.lean#L77-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/GrowthGaloisInvariantsModPrimePowerLattice.lean#L77-L102

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_87.hex_4e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSmulMemBis
import Definitions.hex_d3.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GrowthGaloisInvariantsModPrimePowerLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrowthOfInvariants

theorem GlobalTheory.CompanionTheory.GrowthOfInvariants.card_quot_free {O M : Type} [CommRing O] [AddCommGroup M] [Module O M] {h : ℕ}
    (e : M ≃ₗ[O] (Fin h → O)) (a : O) :
    Nat.card (M ⧸ (Ideal.span {a} • ⊤ : Submodule O M)) = Nat.card (O ⧸ Ideal.span {a}) ^ h := by sorry
