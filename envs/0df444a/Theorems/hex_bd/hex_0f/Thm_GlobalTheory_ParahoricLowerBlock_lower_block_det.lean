-- Prove2me | Theorems.hex_bd.hex_0f.Thm_GlobalTheory_ParahoricLowerBlock_lower_block_det
-- name    : GlobalTheory.ParahoricLowerBlock.lower_block_det
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:51:42.368642+00:00
-- url     : https://prove2.me/theorems/bd0f9881-15da-55be-b29c-11d9c9f5c702
-- title:
--   Parahoric Lower Block: lower block det
-- statement:
--   The Parahoric Lower Block construction uses the lower block det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TwoBlockParahoricLowerBlockDetTameCharacter.lean#L16-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TwoBlockParahoricLowerBlockDetTameCharacter.lean#L16-L40

import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_03.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TwoBlockParahoricLowerBlockDetTameCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling
  GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
open GlobalTheory GlobalTheory.ParahoricLowerBlock
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.ParahoricLowerBlock.lower_block_det (A D : Type) [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    (j : GL (A ⊕ D) k) (hj : j ∈ parahoric k A D) :
    ∃ a b : 𝒪[k], (j : Matrix (A ⊕ D) (A ⊕ D) k).toBlocks₂₂.det = algebraMap 𝒪[k] k a ∧
      ((j⁻¹ : GL (A ⊕ D) k) : Matrix (A ⊕ D) (A ⊕ D) k).toBlocks₂₂.det = algebraMap 𝒪[k] k b ∧
      IsLocalRing.residue 𝒪[k] (a * b) = 1 := by sorry
