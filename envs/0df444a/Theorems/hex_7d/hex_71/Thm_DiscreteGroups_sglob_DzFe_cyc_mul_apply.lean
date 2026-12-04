-- Prove2me | Theorems.hex_7d.hex_71.Thm_DiscreteGroups_sglob_DzFe_cyc_mul_apply
-- name    : DiscreteGroups.sglob.DzFe.cyc_mul_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:04:15.143829+00:00
-- url     : https://prove2.me/theorems/7d71d893-d60b-5e6d-a2fc-b3a8d1ce2949
-- title:
--   Dz Fe: cyc mul apply
-- statement:
--   The Dz Fe construction uses the cyc mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeDec.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeDec.lean#L39-L45

import Mathlib
import Definitions.hex_08.hex_a7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeMat
import Definitions.hex_d8.hex_e9.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeDec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open GlobalTheory.GLq GlobalTheory.Whittaker GlobalTheory.SmGL Matrix
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}

theorem DiscreteGroups.sglob.DzFe.cyc_mul_apply (Z : Mt g (m + 1)) (i k : Fin (m + 1)) :
    ((cyc g (m + 1) : Gn g (m + 1)) * Z : Mt g (m + 1)) i k = Z ((finRotate (m + 1)).symm i) k := by sorry
