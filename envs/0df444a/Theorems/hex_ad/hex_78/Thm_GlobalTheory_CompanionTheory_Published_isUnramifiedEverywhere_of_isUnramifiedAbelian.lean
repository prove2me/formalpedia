-- Prove2me | Theorems.hex_ad.hex_78.Thm_GlobalTheory_CompanionTheory_Published_isUnramifiedEverywhere_of_isUnramifiedAbelian
-- name    : GlobalTheory.CompanionTheory.Published.isUnramifiedEverywhere_of_isUnramifiedAbelian
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:23:29.122816+00:00
-- url     : https://prove2.me/theorems/ad78085c-e5de-57c8-8bf5-a8efb23035ea
-- title:
--   Published: is Unramified Everywhere of is Unramified Abelian
-- statement:
--   The Published construction uses the is Unramified Everywhere of is Unramified Abelian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ComplexMultiplicationJacquetShalika.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ComplexMultiplicationJacquetShalika.lean#L37-L42

import Mathlib
import Definitions.hex_ec.hex_d2.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_ComplexMultiplicationJPremises
import Definitions.hex_df.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassField
import Definitions.hex_eb.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ComplexMultiplicationJacquetShalika
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Published
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

theorem GlobalTheory.CompanionTheory.Published.isUnramifiedEverywhere_of_isUnramifiedAbelian [IsTotallyComplex K]
    {M : IntermediateField K ℂ} [NumberField M] (h : GlobalTheory.Published.IsUnramifiedAbelian M) :
    IsUnramifiedEverywhere K M := by sorry
