-- Prove2me | Theorems.hex_c9.hex_7a.Thm_WlocSk_UnitaryGroupBasics_psiGen_conj
-- name    : WlocSk.UnitaryGroupBasics.psiGen_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:22:27.00213+00:00
-- url     : https://prove2.me/theorems/c97a2836-eabc-5780-9911-faa973fd03ee
-- title:
--   Unitary Group Basics: psi Gen conj
-- statement:
--   The Unitary Group Basics construction uses the psi Gen conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/MulVecApplyOfRow.lean#L191-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/MulVecApplyOfRow.lean#L191-L199

import Definitions.hex_30.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ColOfLeftInv
import Definitions.hex_f5.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_MulVecApplyOfRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S
noncomputable section
open WlocSk WlocSk.UnitaryGroupBasics
variable {k r : ℕ}

theorem WlocSk.UnitaryGroupBasics.psiGen_conj (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ)
    {h m : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hh : h ∈ UWset k r z) : psiGen k r z c (h⁻¹ * m * h) = psiGen k r z c m := by sorry
