-- Prove2me | Theorems.hex_d4.hex_d3.Thm_GlobalTheory_CompanionTheory_LocDual_CobDetect_finite_sol
-- name    : GlobalTheory.CompanionTheory.LocDual.CobDetect.finite_sol
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:03:00.972169+00:00
-- url     : https://prove2.me/theorems/d4d3e676-aae8-5b64-a876-d71a42dfd9c7
-- title:
--   Cob Detect: finite sol
-- statement:
--   The Cob Detect construction uses the finite sol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/ExistsLimitOfCauchyAdicFiltration.lean#L73-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/ExistsLimitOfCauchyAdicFiltration.lean#L73-L87

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_64.hex_d9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMore
import Definitions.hex_e1.hex_37.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsLimitOfCauchyAdicFiltration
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.CobDetect
variable {G : Type} [Group G] [TopologicalSpace G] {LL : Type} [Field LL] {O : Type} [CommRing O]
    [Algebra O LL] {V : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
    {ρ : Representation LL G V} (L : WeaklyAdmissibleFiltrations.Lattice (O := O) ρ) (ϖ : O)

theorem GlobalTheory.CompanionTheory.LocDual.CobDetect.finite_sol (w : G × G → ↥L.T) (n : ℕ) (hfin : Finite ↥(quotientCocycles L (pw L ϖ n) (stable_pw L ϖ n))) :
    Finite {c // Sol L ϖ w n c} := by sorry
