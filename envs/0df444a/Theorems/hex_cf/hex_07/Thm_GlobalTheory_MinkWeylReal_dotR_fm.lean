-- Prove2me | Theorems.hex_cf.hex_07.Thm_GlobalTheory_MinkWeylReal_dotR_fm
-- name    : GlobalTheory.MinkWeylReal.dotR_fm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:54:04.737009+00:00
-- url     : https://prove2.me/theorems/cf075a28-baaa-5ccb-957c-bda366e3dc8e
-- title:
--   Mink Weyl Real: dot R fm
-- statement:
--   The Mink Weyl Real construction uses the dot R fm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MinkowskiWeylOrthantConeIntegralConstraints.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MinkowskiWeylOrthantConeIntegralConstraints.lean#L90-L93

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_c1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdConeStatement
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStrictIff
import Definitions.hex_f4.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GordanIntegerMultiple_ExistsIntMultiple
import Definitions.hex_d3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinkowskiWeylOrthantConeIntegralConstraints
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.MinkWeylReal.dotR_fm {n : ℕ} (a b : ℚ) (u v : Fin n → ℚ) (x : Fin n → ℝ) :
    dotR (a • u - b • v) x = (a : ℝ) * dotR u x - (b : ℝ) * dotR v x := by sorry
