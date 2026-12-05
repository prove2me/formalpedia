-- Prove2me | Theorems.hex_cb.hex_a5.Thm_GlobalTheory_ShapeSmoothFinite_continuous_matCoord_ujMat
-- name    : GlobalTheory.ShapeSmoothFinite.continuous_matCoord_ujMat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:51:28.47021+00:00
-- url     : https://prove2.me/theorems/cba556bd-4baa-5499-837d-afe69d9daf67
-- title:
--   Shape Smooth Finite: continuous mat Coord uj Mat
-- statement:
--   The Shape Smooth Finite construction uses the continuous mat Coord uj Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PseudoCoeffShapeSmoothCompactSupport.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PseudoCoeffShapeSmoothCompactSupport.lean#L12-L13

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_cb.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffMulPolyMemCcMat
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastSide
import Definitions.hex_c9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBiFiniteSubspace
import Definitions.hex_fb.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoCoeffShapeSmoothCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Orb GlobalTheory.PsCo.Pc1
open Formalism.REAL (UJ KG toM)
open GlobalTheory GlobalTheory.ShapeSmoothFinite

theorem GlobalTheory.ShapeSmoothFinite.continuous_matCoord_ujMat {n : ℕ} (ε : Fin n → Bool) : Continuous (matCoord (ujMat ε)) := by sorry
