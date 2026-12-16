-- Prove2me | Theorems.hex_a4.hex_d7.Thm_P2M_GlobalTheory_PolFan_LinOn_finrank_int_eq__bbb09d6241db
-- name    : P2M_GlobalTheory_PolFan_LinOn_finrank_int_eq__bbb09d6241db
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:58:30.190824+00:00
-- url     : https://prove2.me/theorems/a4d7404c-de92-5c13-aba3-58173a14d7d8
-- title:
--   P2 M Global Theory Pol Fan Lin On finrank int eq  bbb09d6241db: P2 M Global Theory Pol Fan Lin On finrank int eq  bbb09d6241db
-- statement:
--   The P2 M Global Theory Pol Fan Lin On finrank int eq  bbb09d6241db construction uses the P2 M Global Theory Pol Fan Lin On finrank int eq  bbb09d6241db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LinearOnIsFineOfLinearOnPolarisationBaseFunction.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LinearOnIsFineOfLinearOnPolarisationBaseFunction.lean#L11-L14

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_96.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearOnIsFineOfLinearOnPolarisationBaseFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.LinOn

theorem P2M_GlobalTheory_PolFan_LinOn_finrank_int_eq__bbb09d6241db (E : Type) [Field E] [NumberField E] (X : Type) [AddCommGroup X] [Module (𝓞 E) X] :
    Module.finrank ℤ X = Module.finrank ℚ E * Module.finrank (𝓞 E) X := by sorry

alias «GlobalTheory».«PolFan».«LinOn».«finrank_int_eq'» := P2M_GlobalTheory_PolFan_LinOn_finrank_int_eq__bbb09d6241db
