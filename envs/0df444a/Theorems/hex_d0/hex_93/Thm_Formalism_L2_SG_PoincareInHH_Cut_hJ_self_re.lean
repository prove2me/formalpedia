-- Prove2me | Theorems.hex_d0.hex_93.Thm_Formalism_L2_SG_PoincareInHH_Cut_hJ_self_re
-- name    : Formalism.L2.SG.PoincareInHH.Cut.hJ_self_re
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:43:31.680184+00:00
-- url     : https://prove2.me/theorems/d0936b55-aa28-5403-95f4-b729da596d41
-- title:
--   Cut: h J self re
-- statement:
--   The Cut construction uses the h J self re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHDef.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHDef.lean#L39-L46

import Mathlib
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace ComplexConjugate
open Matrix Finset
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {n : ℕ}

theorem Formalism.L2.SG.PoincareInHH.Cut.hJ_self_re (ε : Fin n → Bool) (y : Fin n → ℂ) :
    (hJ ε y y).re = ∑ i, (if ε i then (1 : ℝ) else -1) * Complex.normSq (y i) := by sorry
