-- Prove2me | Theorems.hex_4e.hex_d8.Thm_GlobalTheory_AtG_row_atG_of_jetSplitAmb
-- name    : GlobalTheory.AtG.row_atG_of_jetSplitAmb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:28:34.895462+00:00
-- url     : https://prove2.me/theorems/4ed85b5c-cf92-5cf1-bb7c-50f169180b44
-- title:
--   At G: row at G of jet Split Amb
-- statement:
--   The At G construction uses the row at G of jet Split Amb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypePrimePeriodRowOfConstructedPointChains.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypePrimePeriodRowOfConstructedPointChains.lean#L15-L28

import Mathlib
import Definitions.hex_82.hex_15.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetSplitAmb
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_60.hex_35.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
import Definitions.hex_61.hex_8f.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaj
import Definitions.hex_fa.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetTableBoundConstantOneOfChainAgreementStatement
import Definitions.hex_d2.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelDegreesSmallAgainstTypePrimesStatement
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimePeriodRowOfConstructedPointChains
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AtG
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Fc GlobalTheory.Mem.Top GlobalTheory.AtG

theorem GlobalTheory.AtG.row_atG_of_jetSplitAmb : JetSplitAmb → ∀ {Bd : BdT} (Q : V4.Slot) (Lk : LkT Bd),
    RowE Q Lk (fun _ D O _ _ => ∀ μ, (μ = D.what₂.mu0 ∨ ∃ w, μ = D.what₂.muAt w) → TiesAt D O.ex.errX O.X μ) →
    Row Q Lk fun 𝒜 _ => Closed (W3 𝒜) fun Fm _ => ∃ C1, (∃ x0, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i,
      Formalism.L2.G.Adm2InU.UsedTuplesBoundByConstant (Fm.D x i) (Fm.L x i) (Fm.ex x hx i).errX C1) ∧ WeightDegreeSizes.familySizeBoundAtTypePrime Fm C1 := by sorry
