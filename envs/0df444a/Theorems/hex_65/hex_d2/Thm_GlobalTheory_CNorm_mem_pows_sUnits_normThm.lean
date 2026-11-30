-- Prove2me | Theorems.hex_65.hex_d2.Thm_GlobalTheory_CNorm_mem_pows_sUnits_normThm
-- name    : GlobalTheory.CNorm.mem_pows_sUnits_normThm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T20:27:53.847059+00:00
-- url     : https://prove2.me/theorems/65d20f15-fe6f-5d54-9b2d-5b79222d5b95
-- title:
--   CNorm: mem pows s Units norm Thm
-- statement:
--   The CNorm construction uses the mem pows s Units norm Thm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/SUnitMemKummerNormsOfLocalNorms.lean#L67-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/SUnitMemKummerNormsOfLocalNorms.lean#L67-L81

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_8e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemPowsSUnitsChooseTStatement
import Definitions.hex_09.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FirstInequalitySUnitsPrimeDegreeStatement
import Definitions.hex_ca.hex_47.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PowOfSUnitLocalPowerAtPlacesStatement
import Definitions.hex_d7.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitsMappingToPowersLeUnitsLocalKummerNormsStatement
import Definitions.hex_12.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAdmissiblePlacesContainingPrimeSupersetMon
import Definitions.hex_ab.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PowsSubgroupOfSelfSPow
import Definitions.hex_18.hex_da.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitsUnionSupPowersEqTopAtPlacesStatement
import Definitions.hex_bc.hex_03.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PowCountPlacesNotLocalPowerLeIndexStatement
import Definitions.hex_b3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitsLocalPowersAtPlacesIndexLeStatement
import Definitions.hex_bd.hex_86.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SUnitMemKummerNormsOfLocalNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
open GlobalTheory GlobalTheory.CNorm

theorem GlobalTheory.CNorm.mem_pows_sUnits_normThm (p : ℕ) (hp : 0 < p) (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (y : Fˣ) (hy : y ∈ sUnits F S)
    (h : ∃ r : F, r ^ p = (y : F)) : y ∈ pows p (sUnits F S) := by sorry
