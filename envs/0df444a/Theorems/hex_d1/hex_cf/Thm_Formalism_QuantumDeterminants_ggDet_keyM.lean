-- Prove2me | Theorems.hex_d1.hex_cf.Thm_Formalism_QuantumDeterminants_ggDet_keyM
-- name    : Formalism.QuantumDeterminants.ggDet_keyM
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T10:18:39.66424+00:00
-- url     : https://prove2.me/theorems/d1cfd4ab-8da3-4bca-963a-85e1896acd12
-- title:
--   Quantum Determinants: gg Det key M
-- statement:
--   The Quantum Determinants construction uses the gg Det key M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FormalDegreeBessel/FormalDegreeRatio/ReverseCauchySchwarzHolds.lean#L91-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FormalDegreeBessel/FormalDegreeRatio/ReverseCauchySchwarzHolds.lean#L91-L102

import Definitions.hex_46.hex_e5.Def_Formalism_FormalDegreeBessel_StatementG
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option linter.unusedSimpArgs false
noncomputable section
open Formalism Formalism.QuantumDeterminants

theorem Formalism.QuantumDeterminants.ggDet_keyM (n : ℕ) (Z W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (α β : ℂ) :
    (fromBlocks (α • ggLastU n) Z W (β • ggLastU n)).det =
      (-1) ^ (n + 1) * (Z.det * W.det - α * β * (Z.submatrix Fin.castSucc Fin.castSucc).det *
        (W.submatrix Fin.castSucc Fin.castSucc).det) := by sorry
