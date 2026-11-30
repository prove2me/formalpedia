-- Prove2me | Theorems.hex_d1.hex_c3.Thm_ChannelCapacity_exists_unique_capacity_achieving_prior
-- name    : ChannelCapacity.exists_unique_capacity_achieving_prior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-20T21:40:55.802567+00:00
-- url     : https://prove2.me/theorems/d1c390c3-7cb0-4f66-bb2f-114d9923cdef
-- title:
--   Channel Capacity: exists unique capacity achieving prior
-- statement:
--   The Channel Capacity construction uses the exists unique capacity achieving prior property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/ChannelCapacity/Capacity.lean#L78-L101
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/ChannelCapacity/Capacity.lean#L78-L101

module
public import Definitions.hex_59.hex_bc.Def_LeanPool_ChannelCapacity_NonDegeneracy
public import Definitions.hex_d9.hex_4a.Def_LeanPool_ChannelCapacity_StrictConcavity
public import Definitions.hex_a8.hex_c3.Def_LeanPool_ChannelCapacity_Capacity
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open ProbabilityTheory
open ChannelCapacity
open ProbabilityMeasure
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem ChannelCapacity.exists_unique_capacity_achieving_prior
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (k : Kernel α β) [IsMarkovKernel k]
    (h : Kernel.InjectivePriorPushforward k)
    (hWC : Kernel.WellConditionedForCapacity k)
    [TopologicalSpace (ProbabilityMeasure α)]
    (hNonempty : (Set.univ : Set (ProbabilityMeasure α)).Nonempty)
    (hCompact : IsCompact (Set.univ : Set (ProbabilityMeasure α)))
    (hUsc : UpperSemicontinuous fun p : ProbabilityMeasure α => mutualInformation p k) :
    ∃! p : ProbabilityMeasure α, mutualInformation p k = channelCapacity k := by sorry
