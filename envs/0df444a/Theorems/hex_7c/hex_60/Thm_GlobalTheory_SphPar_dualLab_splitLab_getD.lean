-- Prove2me | Theorems.hex_7c.hex_60.Thm_GlobalTheory_SphPar_dualLab_splitLab_getD
-- name    : GlobalTheory.SphPar.dualLab_splitLab_getD
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:24:09.170877+00:00
-- url     : https://prove2.me/theorems/7c604406-87f5-5cf4-a075-de096e10e7e8
-- title:
--   Sph Par: dual Lab split Lab get D
-- statement:
--   The Sph Par construction uses the dual Lab split Lab get D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalCoefficientElementarySymm.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalCoefficientElementarySymm.lean#L8-L18

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_ed.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalCoefficientElementarySymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Formalism.UG Formalism.IndefR.Mult GlobalTheory.SphPar Polynomial
open GlobalTheory GlobalTheory.SphPar

theorem GlobalTheory.SphPar.dualLab_splitLab_getD (n k : ℕ) (i : ℕ) :
    (dualLab (splitLab n k)).getD i 0 = if i < k then 1 else 0 := by sorry
