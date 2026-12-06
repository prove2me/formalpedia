-- Prove2me | Theorems.hex_a3.hex_fb.Thm_GlobalTheory_PetAdd_cnorm_add_le
-- name    : GlobalTheory.PetAdd.cnorm_add_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:03:09.637488+00:00
-- url     : https://prove2.me/theorems/a3fb5445-a46e-5d87-96d7-0d39e7cdb0c7
-- title:
--   Pet Add: cnorm add le
-- statement:
--   The Pet Add construction uses the cnorm add le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeterssonNormComponentAddLeOfGramFrame.lean#L7-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeterssonNormComponentAddLeOfGramFrame.lean#L7-L15

import Mathlib
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_3b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeterssonNormComponentAddLeOfGramFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.AllWt
open GlobalTheory GlobalTheory.PetAdd

theorem GlobalTheory.PetAdd.cnorm_add_le {ι : Type} [Fintype ι] (u w : ι → ℂ) :
    Formalism.HermitianLatticesTheory.cnorm (u + w) ≤ Formalism.HermitianLatticesTheory.cnorm u + Formalism.HermitianLatticesTheory.cnorm w := by sorry
