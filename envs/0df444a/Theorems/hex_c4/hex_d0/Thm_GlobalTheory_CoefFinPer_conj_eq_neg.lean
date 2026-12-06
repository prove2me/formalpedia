-- Prove2me | Theorems.hex_c4.hex_d0.Thm_GlobalTheory_CoefFinPer_conj_eq_neg
-- name    : GlobalTheory.CoefFinPer.conj_eq_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:48:17.264586+00:00
-- url     : https://prove2.me/theorems/c4d0faeb-61d5-5e36-853f-dee97f0c4c6b
-- title:
--   Coef Fin Per: conj eq neg
-- statement:
--   The Coef Fin Per construction uses the conj eq neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialFourierOpenSubgroupSupport.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialFourierOpenSubgroupSupport.lean#L31-L37

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFixedBySmallHeisenbergLattice
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_59.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatSupportBoundedDenominators
import Definitions.hex_fa.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFourierOpenSubgroupSupport
import Theorems.hex_04.hex_e0.Thm_Formalism_LFunctionChainParameters_characterSumData_PB_conj_eq_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM GlobalTheory.AdelicU Filter Topology
open GlobalTheory GlobalTheory.CoefFinPer

theorem GlobalTheory.CoefFinPer.conj_eq_neg {G : Type} [AddCommGroup G] (ψ : AddChar G ℂ) (hψ : ∀ t, ‖ψ t‖ = 1) (t : G) :
    starRingEnd ℂ (ψ t) = ψ (-t) := by sorry
