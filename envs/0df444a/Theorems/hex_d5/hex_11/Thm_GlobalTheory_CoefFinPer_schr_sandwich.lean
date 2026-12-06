-- Prove2me | Theorems.hex_d5.hex_11.Thm_GlobalTheory_CoefFinPer_schr_sandwich
-- name    : GlobalTheory.CoefFinPer.schr_sandwich
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:49:01.166489+00:00
-- url     : https://prove2.me/theorems/d511a269-cdff-5319-b4e0-85541673787e
-- title:
--   Coef Fin Per: schr sandwich
-- statement:
--   The Coef Fin Per construction uses the schr sandwich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialFourierOpenSubgroupSupport.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialFourierOpenSubgroupSupport.lean#L22-L29

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFixedBySmallHeisenbergLattice
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_59.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatSupportBoundedDenominators
import Definitions.hex_fa.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFourierOpenSubgroupSupport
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

theorem GlobalTheory.CoefFinPer.schr_sandwich {R : Type} [CommRing R] [Invertible (2 : R)] (ψ : AddChar R ℂ) {κ : Type} [Fintype κ]
    (a w : (κ → R) × (κ → R)) (φ : (κ → R) → ℂ) (ha : GlobalTheory.WeilM.schr ψ a φ = φ) :
    GlobalTheory.WeilM.schr ψ a (GlobalTheory.WeilM.schr ψ w φ) = GlobalTheory.WeilM.schr ψ (a + w + a) φ := by sorry
