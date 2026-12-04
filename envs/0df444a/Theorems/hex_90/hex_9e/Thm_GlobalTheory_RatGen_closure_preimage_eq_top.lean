-- Prove2me | Theorems.hex_90.hex_9e.Thm_GlobalTheory_RatGen_closure_preimage_eq_top
-- name    : GlobalTheory.RatGen.closure_preimage_eq_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:43:45.926003+00:00
-- url     : https://prove2.me/theorems/909e0651-1b27-5103-b327-9933bbee69a0
-- title:
--   Rat Gen: closure preimage eq top
-- statement:
--   The Rat Gen construction uses the closure preimage eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalPointsGenerate.lean#L14-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalPointsGenerate.lean#L14-L33

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_a2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RealAdelesCmFieldEquivComplexCmType
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_1b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointsGenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RatGen
open scoped TensorProduct Matrix ComplexOrder

theorem GlobalTheory.RatGen.closure_preimage_eq_top {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PreconnectedSpace G] (φ : Γ →* G) (hφ : DenseRange φ) (N : Set G) (hN : IsOpen N) (h1 : (1 : G) ∈ N) :
    Subgroup.closure (φ ⁻¹' N) = ⊤ := by sorry
