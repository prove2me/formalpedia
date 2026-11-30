-- Prove2me | Theorems.hex_ad.hex_0e.Thm_GlobalTheory_CompanionTheory_LatTop_mem_of_dual_dual
-- name    : GlobalTheory.CompanionTheory.LatTop.mem_of_dual_dual
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:01:51.924198+00:00
-- url     : https://prove2.me/theorems/ad0e5613-ab87-533b-848e-cf6bd8772379
-- title:
--   Lat Top: mem of dual dual
-- statement:
--   The Lat Top construction uses the mem of dual dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/LatticeOpenCompactNhdsBasis.lean#L62-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/LatticeOpenCompactNhdsBasis.lean#L62-L86

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_88.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisOfFullLattice
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_0d.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LatticeOpenCompactNhdsBasis
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatTop
variable {LL O V : Type} [Field LL] [CommRing O] [IsDomain O] [Algebra O LL] [IsFractionRing O LL]
  [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]

theorem GlobalTheory.CompanionTheory.LatTop.mem_of_dual_dual {V' : Type} [AddCommGroup V'] [Module LL V'] [FiniteDimensional LL V]
    [FiniteDimensional LL V'] (M : Submodule O V) (hfg : M.FG) (hfree : Module.Free O M)
    (hspan : Submodule.span LL (M : Set V) = ⊤) (M' : Set V') (P : V →ₗ[LL] V' →ₗ[LL] LL)
    (hinj : ∀ y, (∀ x, P x y = 0) → y = 0) (hrank : finrank LL V = finrank LL V')
    (hM' : ∀ y, y ∈ M' ↔ ∀ x ∈ M, ∃ a : O, P x y = algebraMap O LL a)
    (x : V) (hx : ∀ y ∈ M', ∃ a : O, P x y = algebraMap O LL a) : x ∈ M := by sorry
