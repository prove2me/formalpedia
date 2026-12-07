-- Prove2me | Theorems.hex_6a.hex_fe.Thm_P2M_GlobalTheory_TwLat_ClSurj_map_PhiU__cf7f316b6650
-- name    : P2M_GlobalTheory_TwLat_ClSurj_map_PhiU__cf7f316b6650
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:29:21.935804+00:00
-- url     : https://prove2.me/theorems/6afed007-1691-56d6-854d-0e86b43abb7a
-- title:
--   P2 M Global Theory Tw Lat Cl Surj map Phi U  cf7f316b6650: P2 M Global Theory Tw Lat Cl Surj map Phi U  cf7f316b6650
-- statement:
--   The P2 M Global Theory Tw Lat Cl Surj map Phi U  cf7f316b6650 construction uses the P2 M Global Theory Tw Lat Cl Surj map Phi U  cf7f316b6650 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTwistedConjDeltaOfUnitModNorms.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTwistedConjDeltaOfUnitModNorms.lean#L49-L54

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_cb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyMulLeftGeneratorEqMapSymmStatement
import Definitions.hex_60.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FullLatticeSandwichBetweenIntegralElements
import Definitions.hex_01.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjOfCharpolyEqOfCharpolySeparableStatement
import Definitions.hex_fd.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraceFormOfUnitaryGeneratorInvariantFormStatement
import Definitions.hex_18.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceFormGramAsymmetryForcesBetaRelationStatement
import Definitions.hex_a1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwistedConjDeltaOfUnitModNorms
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.TwLat GlobalTheory.TwLat.ClSurj
variable {R : Type} [CommRing R] {n : ℕ}

theorem P2M_GlobalTheory_TwLat_ClSurj_map_PhiU__cf7f316b6650 (c : R →+* R) : GeneralLinearGroup.map c (PhiU n R) = PhiU n R := by sorry

alias «GlobalTheory».«TwLat».«ClSurj».«map_PhiU'» := P2M_GlobalTheory_TwLat_ClSurj_map_PhiU__cf7f316b6650
