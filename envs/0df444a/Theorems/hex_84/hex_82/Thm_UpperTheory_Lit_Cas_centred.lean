-- Prove2me | Theorems.hex_84.hex_82.Thm_UpperTheory_Lit_Cas_centred
-- name    : UpperTheory.Lit.Cas.centred
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:43:03.655492+00:00
-- url     : https://prove2.me/theorems/8482e2b9-03fb-5802-aeb3-a12f619e1930
-- title:
--   Cas: centred
-- statement:
--   The Cas construction uses the centred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/GlnTCentred.lean#L12-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/GlnTCentred.lean#L12-L81

import Mathlib
import Definitions.hex_44.hex_c7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_CasselmanSuffTemp
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_0f.hex_43.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__EssSquareIntegrableSegments_494181717effd488
import Definitions.hex_44.hex_a3.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_TSchur
import Definitions.hex_19.hex_73.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_TUnitcent
import Definitions.hex_e8.hex_52.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_GlnTCentred
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas

theorem UpperTheory.Lit.Cas.centred :
    GlobalTheory.Published.EssSquareIntegrableSegments → GlobalTheory.Published.IrreducibleAdmissibleGL → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k] (Δ : Segment k) (y : IrrGL k), IsLSeg Δ y.rep → (∀ (t : kˣ) (c : ℂ), ScalarBy y t c → ‖c‖ = 1) → IsSqIntCoeff y.rep := by sorry
