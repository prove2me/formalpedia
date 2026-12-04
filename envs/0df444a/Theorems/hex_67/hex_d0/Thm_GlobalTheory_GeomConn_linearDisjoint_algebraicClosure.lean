-- Prove2me | Theorems.hex_67.hex_d0.Thm_GlobalTheory_GeomConn_linearDisjoint_algebraicClosure
-- name    : GlobalTheory.GeomConn.linearDisjoint_algebraicClosure
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:38:12.524485+00:00
-- url     : https://prove2.me/theorems/67d0cb41-f98b-5507-8095-389ee137e61f
-- title:
--   Geom Conn: linear Disjoint algebraic Closure
-- statement:
--   The Geom Conn construction uses the linear Disjoint algebraic Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/LinearDisjointAlgebraicClosure.lean#L20-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/LinearDisjointAlgebraicClosure.lean#L20-L44

import Mathlib
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_ad.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompOrd
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsOpenSameModel
import Definitions.hex_8a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteImageOfLocallyConstantOnHolomorphicFamilie
import Definitions.hex_9a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsFiniteExtGeomIntegralLocalization
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_06.hex_28.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LinearDisjointAlgebraicClosure
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeomConn
open scoped TensorProduct IntermediateField
open Topology Filter

theorem GlobalTheory.GeomConn.linearDisjoint_algebraicClosure {K Ω L : Type} [Field K] [CharZero K] [Field Ω] [Field L] [Algebra K Ω]
    [Algebra Ω L] [Algebra K L] [IsScalarTower K Ω L]
    (h : ∀ a : Ω, IsAlgebraic K a → a ∈ (algebraMap K Ω).range) : (algebraicClosure K L).LinearDisjoint Ω := by sorry
