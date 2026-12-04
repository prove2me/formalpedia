-- Prove2me | Theorems.hex_b0.hex_d6.Thm_P2M_GlobalTheory_NormUnitInert_conj_eq__d979b0e7bdf6
-- name    : P2M_GlobalTheory_NormUnitInert_conj_eq__d979b0e7bdf6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:24:09.793466+00:00
-- url     : https://prove2.me/theorems/b0d66445-5b5e-5d70-ab3f-b2044c9660e6
-- title:
--   P2 M Global Theory Norm Unit Inert conj eq  d979b0e7bdf6: P2 M Global Theory Norm Unit Inert conj eq  d979b0e7bdf6
-- statement:
--   The P2 M Global Theory Norm Unit Inert conj eq  d979b0e7bdf6 construction uses the P2 M Global Theory Norm Unit Inert conj eq  d979b0e7bdf6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormProdCmEmbeddingsEqOneOfInert.lean#L242-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormProdCmEmbeddingsEqOneOfInert.lean#L242-L242

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_22.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormProdCmEmbeddingsEqOneOfInert
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.FrobeniusOrbits
open scoped TensorProduct
open GlobalTheory GlobalTheory.NormUnitInert
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_GlobalTheory_NormUnitInert_conj_eq__d979b0e7bdf6 : D.host.conj = D.host.sigmaOf (D.R.cc) := by sorry

alias «GlobalTheory».«NormUnitInert».«conj_eq'» := P2M_GlobalTheory_NormUnitInert_conj_eq__d979b0e7bdf6
