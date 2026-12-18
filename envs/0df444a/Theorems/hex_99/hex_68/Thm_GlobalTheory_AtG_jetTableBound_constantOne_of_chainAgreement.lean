-- Prove2me | Theorems.hex_99.hex_68.Thm_GlobalTheory_AtG_jetTableBound_constantOne_of_chainAgreement
-- name    : GlobalTheory.AtG.jetTableBound_constantOne_of_chainAgreement
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:01:33.409677+00:00
-- url     : https://prove2.me/theorems/99686440-a4ac-5700-a6c7-bb2ff263aea5
-- title:
--   At G: jet Table Bound constant One of chain Agreement
-- statement:
--   The At G construction uses the jet Table Bound constant One of chain Agreement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/JetTableBoundConstantOneOfChainAgreement.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/JetTableBoundConstantOneOfChainAgreement.lean#L11-L15

import Mathlib
import Definitions.hex_82.hex_15.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetSplitAmb
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_60.hex_35.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
import Definitions.hex_61.hex_8f.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaj
import Definitions.hex_e5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodValuationBoundTypePrimePlaceOfChainAgreemeStatement
import Definitions.hex_01.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetTableBoundConstantOneOfChainAgreement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Fc GlobalTheory.Mem.Top GlobalTheory.AtG
open GlobalTheory GlobalTheory.AtG

theorem GlobalTheory.AtG.jetTableBound_constantOne_of_chainAgreement : JetSplitAmb → ∀ (D : D7) (L : SizeData₂ D) (EX : ErrX D) (Dx : DivX D),
    (∀ μ, (μ = D.what₂.mu0 ∨ ∃ w, μ = D.what₂.muAt w) → TiesAt D EX Dx μ) → (∀ i, GlobalTheory.IndefiniteRowSideFullHecke.BadPrimesPeriodBound.SizeAt D i) →
    Formalism.L2.G.Adm2InU.UsedTuplesBoundByConstant D L EX 1 := by sorry
