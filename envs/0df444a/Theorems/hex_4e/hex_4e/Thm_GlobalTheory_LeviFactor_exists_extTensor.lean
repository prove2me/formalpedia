-- Prove2me | Theorems.hex_4e.hex_4e.Thm_GlobalTheory_LeviFactor_exists_extTensor
-- name    : GlobalTheory.LeviFactor.exists_extTensor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:58:30.997423+00:00
-- url     : https://prove2.me/theorems/4e4ed2c8-b559-5e78-94a5-dcef2b704430
-- title:
--   Levi Factor: exists ext Tensor
-- statement:
--   The Levi Factor construction uses the exists ext Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsEquivPiExteriorTensorBlockLevi.lean#L144-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsEquivPiExteriorTensorBlockLevi.lean#L144-L207

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_e2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmRep
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOpenNormalisedSubgroupSubset
import Definitions.hex_53.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContractsTensorProductChain
import Definitions.hex_96.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchurAdmissibleAlt
import Definitions.hex_0f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivExteriorTensorOfIrreducibleProdRep
import Definitions.hex_c7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveTensorLiftEquivariantMapsOfIrreducible
import Definitions.hex_5e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleSmoothQuotient
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_e6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivPiExteriorTensorBlockLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.CuspRep.LocEx Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.LeviFactor
variable {G H V W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.LeviFactor.exists_extTensor (C : Subgroup H) (hCo : IsOpen (C : Set H)) (hCc : IsCompact (C : Set H))
    {τ : Representation ℂ (G × H) V} (hs : IsSmooth τ) (hirr : τ.IsIrreducible) (hadm : FinFixed τ) :
    ∃ (σ : IrrRep G) (ρ : IrrRep H), FinFixed σ.ρ ∧ Nonempty (τ.Equiv (extTensor σ.ρ ρ.ρ)) := by sorry
