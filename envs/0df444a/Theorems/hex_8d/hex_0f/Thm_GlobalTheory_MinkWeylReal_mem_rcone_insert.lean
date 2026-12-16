-- Prove2me | Theorems.hex_8d.hex_0f.Thm_GlobalTheory_MinkWeylReal_mem_rcone_insert
-- name    : GlobalTheory.MinkWeylReal.mem_rcone_insert
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:52:13.995924+00:00
-- url     : https://prove2.me/theorems/8d0fa740-c829-57a1-ace3-dd6167b8b9b2
-- title:
--   Mink Weyl Real: mem rcone insert
-- statement:
--   The Mink Weyl Real construction uses the mem rcone insert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MinkowskiWeylOrthantConeIntegralConstraints.lean#L121-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MinkowskiWeylOrthantConeIntegralConstraints.lean#L121-L143

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_c1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdConeStatement
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStrictIff
import Definitions.hex_f4.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GordanIntegerMultiple_ExistsIntMultiple
import Definitions.hex_d3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinkowskiWeylOrthantConeIntegralConstraints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
set_option autoImplicit false
open GlobalTheory GlobalTheory.MinkWeylReal
open Finset GordanGenProof

theorem GlobalTheory.MinkWeylReal.mem_rcone_insert {n : ℕ} {T : Finset (Fin n → ℚ)} {w : Fin n → ℚ} (hw : w ∉ T)
    (x : Fin n → ℝ) :
    x ∈ rcone (insert w T) ↔ ∃ t : ℝ, 0 ≤ t ∧ x - t • castR w ∈ rcone T := by sorry
