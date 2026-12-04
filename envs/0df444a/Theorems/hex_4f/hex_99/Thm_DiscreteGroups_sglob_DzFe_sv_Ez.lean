-- Prove2me | Theorems.hex_4f.hex_99.Thm_DiscreteGroups_sglob_DzFe_sv_Ez
-- name    : DiscreteGroups.sglob.DzFe.sv_Ez
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:36:01.880875+00:00
-- url     : https://prove2.me/theorems/4f992864-d055-506e-ab3f-6b2cdb276ae1
-- title:
--   Dz Fe: sv Ez
-- statement:
--   The Dz Fe construction uses the sv Ez property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeSv.lean#L91-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeSv.lean#L91-L104

import Mathlib
import Definitions.hex_5d.hex_09.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcFin
import Definitions.hex_60.hex_79.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeSv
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
open GlobalTheory.GLq Matrix
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
variable (ψ₀ : AddChar (ZMod g) Circle) (τ : FDRep ℂ (Gn g (m + 1)))

theorem DiscreteGroups.sglob.DzFe.sv_Ez (hτ : IsCusp τ.character) (hm : 0 < m) (v : τ) : sv ψ₀ τ Ez v = 0 := by sorry
