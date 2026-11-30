-- Prove2me | Theorems.hex_80.hex_64.Thm_Formalism_QuantumDeterminants_GBasic_sig_lo
-- name    : Formalism.QuantumDeterminants.GBasic.sig_lo
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T20:33:08.019784+00:00
-- url     : https://prove2.me/theorems/8064f576-64b8-4e7f-9429-9c1bb21c5324
-- title:
--   GBasic: sig lo
-- statement:
--   The GBasic construction uses the sig lo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FormalDegreeBessel/FormalDegreeRatio/GBasic.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FormalDegreeBessel/FormalDegreeRatio/GBasic.lean#L101-L103

import Definitions.hex_46.hex_e5.Def_Formalism_FormalDegreeBessel_StatementG
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.QuantumDeterminants
open Formalism.QuantumDeterminants.GBasic

theorem Formalism.QuantumDeterminants.GBasic.sig_lo (k r : ℕ) (i : Fin (2 * r + k + 1)) (h : i.val < r) :
    (sig k r i).val = 2 * r + k - i.val := by sorry
