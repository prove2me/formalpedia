-- Prove2me | Theorems.hex_7d.hex_24.Thm_GlobalTheory_T_localBoundTableAllPrimes_sizeConditionSix
-- name    : GlobalTheory.T.localBoundTableAllPrimes_sizeConditionSix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:36:46.952078+00:00
-- url     : https://prove2.me/theorems/7d24b109-69df-5bbe-a505-38352c498c05
-- title:
--   T: local Bound Table All Primes size Condition Six
-- statement:
--   The T construction uses the local Bound Table All Primes size Condition Six property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalBoundTableAllPrimesSizeConditionSixStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalBoundTableAllPrimesSizeConditionSixStatement.lean#L7-L8

import Mathlib
import Definitions.hex_60.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableAllPrimesSizeConditionSix
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_ae.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableAllPrimesSizeConditionSixStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.localBoundTableAllPrimes_sizeConditionSix : ∀ (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (X : KillingConditions.HubData D) (C : ℝ) (tf : TwistedPlaces.Tab L), Concl L P X C → TwistedPlaces.adm6 L (tab L X tf C) := by sorry
