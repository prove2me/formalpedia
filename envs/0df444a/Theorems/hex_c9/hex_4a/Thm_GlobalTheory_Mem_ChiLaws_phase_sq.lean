-- Prove2me | Theorems.hex_c9.hex_4a.Thm_GlobalTheory_Mem_ChiLaws_phase_sq
-- name    : GlobalTheory.Mem.ChiLaws.phase_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:47:38.021416+00:00
-- url     : https://prove2.me/theorems/c94a60ed-0135-59be-9333-5ebf2e095ba7
-- title:
--   Chi Laws: phase sq
-- statement:
--   The Chi Laws construction uses the phase sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TildeCharacterOnUnitary.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TildeCharacterOnUnitary.lean#L30-L34

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_42.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjQuotientOfRationalUnitaryDeterminantMaStatement
import Definitions.hex_a0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryDeterminantKernelOpenAndFactorStatement
import Definitions.hex_9a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnitsStatement
import Definitions.hex_27.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TildeCharacterOnUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr Classical
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ChiLaws

theorem GlobalTheory.Mem.ChiLaws.phase_sq {a u : ℂ} (ha : a ≠ 0) (h : u * starRingEnd ℂ a = a) :
    (a / ((‖a‖ : ℝ) : ℂ)) ^ (2 : ℤ) = u := by sorry
