-- Prove2me | Theorems.hex_5d.hex_36.Thm_GlobalTheory_CoefPsi_detTwK_inv_invTrK
-- name    : GlobalTheory.CoefPsi.detTwK_inv_invTrK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:48:32.48473+00:00
-- url     : https://prove2.me/theorems/5d36d8ee-80de-5396-8180-0528d171be42
-- title:
--   Coef Psi: det Tw K inv inv Tr K
-- statement:
--   The Coef Psi construction uses the det Tw K inv inv Tr K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqZeroOfFockSSelf.lean#L239-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqZeroOfFockSSelf.lean#L239-L271

import Mathlib
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingMulRight
import Definitions.hex_b0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqBotOrTopOfTensor
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_d3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelPlusSubgroup
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_c9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeadingMinorsWeightVectorEqTensorExtremalVectors
import Definitions.hex_a2.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChiGridHighestWeightEqCompactChainParameter
import Definitions.hex_37.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFockSSelf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open scoped Matrix
open GlobalTheory GlobalTheory.CoefPsi
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CoefPsi.detTwK_inv_invTrK (n : ℕ) (lam : ι → ℕ → ℤ) (lam' : ι → DomWeight n)
    (hl : ∀ τ (i : Fin n), (lam' τ).w i = lam τ i) (g : UG ι n) :
    detTwK lam' (invTrK (fun τ => GlobalTheory.Branching.unitaryIncl n (g τ)))⁻¹ =
      ((detChar n (fun τ => lam τ (n - 1)) g : ℂˣ) : ℂ) := by sorry
