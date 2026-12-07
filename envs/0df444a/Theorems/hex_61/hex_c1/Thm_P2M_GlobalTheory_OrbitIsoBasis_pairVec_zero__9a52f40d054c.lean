-- Prove2me | Theorems.hex_61.hex_c1.Thm_P2M_GlobalTheory_OrbitIsoBasis_pairVec_zero__9a52f40d054c
-- name    : P2M_GlobalTheory_OrbitIsoBasis_pairVec_zero__9a52f40d054c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:30:15.21071+00:00
-- url     : https://prove2.me/theorems/61c1c0a0-77ae-503e-ac89-de66cd4dd903
-- title:
--   P2 M Global Theory Orbit Iso Basis pair Vec zero  9a52f40d054c: P2 M Global Theory Orbit Iso Basis pair Vec zero  9a52f40d054c
-- statement:
--   The P2 M Global Theory Orbit Iso Basis pair Vec zero  9a52f40d054c construction uses the P2 M Global Theory Orbit Iso Basis pair Vec zero  9a52f40d054c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubleCosetOrbitNonsingular.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubleCosetOrbitNonsingular.lean#L25-L26

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_cc.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetOrbitNonsingular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.OrbitIsoBasis

theorem P2M_GlobalTheory_OrbitIsoBasis_pairVec_zero__9a52f40d054c {m n ι X : Type} [Zero X] (e : m ⊕ n ≃ ι) : pairVec e (0 : m → X) (0 : n → X) = 0 := by sorry

alias «GlobalTheory».«OrbitIsoBasis».«pairVec_zero'» := P2M_GlobalTheory_OrbitIsoBasis_pairVec_zero__9a52f40d054c
