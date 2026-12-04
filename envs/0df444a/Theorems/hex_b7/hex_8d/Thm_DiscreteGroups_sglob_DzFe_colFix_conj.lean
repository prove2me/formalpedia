-- Prove2me | Theorems.hex_b7.hex_8d.Thm_DiscreteGroups_sglob_DzFe_colFix_conj
-- name    : DiscreteGroups.sglob.DzFe.colFix_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:20:20.096699+00:00
-- url     : https://prove2.me/theorems/b78d40bd-77b1-5982-8e43-2ea0e4b35a9f
-- title:
--   Dz Fe: col Fix conj
-- statement:
--   The Dz Fe construction uses the col Fix conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/RowFixConj.lean#L12-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/RowFixConj.lean#L12-L59

import Mathlib
import Definitions.hex_89.hex_17.Def_Development_DiscreteGroups_GlobalIrreducibility_LongEltCornerEqCyc
import Definitions.hex_d4.hex_fc.Def_Development_DiscreteGroups_GlobalIrreducibility_RowFixConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ}

theorem DiscreteGroups.sglob.DzFe.colFix_conj [Fact g.Prime] {m k : ℕ} (hk : k < m) (h : GL (Fin (m + 1)) (ZMod g))
    (hh : IsColFix (m - 1 - k) h) :
    ∃ b : GL (Fin m) (ZMod g), (∀ i l : Fin m, i < l → (b : Matrix (Fin m) (Fin m) (ZMod g)) i l = 0) ∧
      corner b = cyc g (m + 1) ^ k * h * (cyc g (m + 1) ^ k)⁻¹ := by sorry
