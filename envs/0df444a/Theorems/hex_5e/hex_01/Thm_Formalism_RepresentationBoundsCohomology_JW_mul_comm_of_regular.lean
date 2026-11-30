-- Prove2me | Theorems.hex_5e.hex_01.Thm_Formalism_RepresentationBoundsCohomology_JW_mul_comm_of_regular
-- name    : Formalism.RepresentationBoundsCohomology.JW.mul_comm_of_regular
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:22:47.036813+00:00
-- url     : https://prove2.me/theorems/5e010431-054d-42b5-870f-24a8447b55ac
-- title:
--   JW: mul comm of regular
-- statement:
--   The JW construction uses the mul comm of regular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/DenseTopActions/DenseTopActionProofs/OneAddPowSubOne.lean#L38-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/DenseTopActions/DenseTopActionProofs/OneAddPowSubOne.lean#L38-L62

import Definitions.hex_8c.hex_0d.Def_Formalism_WachLatticeTwists_DenseTopActions_Statement
import Definitions.hex_51.hex_7d.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_OneAddPowSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JW
open Matrix Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic

theorem Formalism.RepresentationBoundsCohomology.JW.mul_comm_of_regular {R : Type} [CommRing R] {r : ℕ} (Cm P : Matrix (Fin r) (Fin r) R) (c : R)
    (hc : ∀ a, c * a = 0 → a = 0) (h : Cm * P = c • (1 : Matrix (Fin r) (Fin r) R)) :
    P * Cm = c • (1 : Matrix (Fin r) (Fin r) R) := by sorry
