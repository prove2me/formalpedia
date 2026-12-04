-- Prove2me | Theorems.hex_9b.hex_9a.Thm_DiscreteGroups_sglob_DzFe_rowFix_conj
-- name    : DiscreteGroups.sglob.DzFe.rowFix_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:20:34.984336+00:00
-- url     : https://prove2.me/theorems/9b9a77f7-8073-5a95-93c1-69a63f28a4e6
-- title:
--   Dz Fe: row Fix conj
-- statement:
--   The Dz Fe construction uses the row Fix conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/RowFixConj.lean#L61-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/RowFixConj.lean#L61-L110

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

theorem DiscreteGroups.sglob.DzFe.rowFix_conj [Fact g.Prime] {m k : ℕ} (hk : k < m) (h : GL (Fin (m + 1)) (ZMod g))
    (hh : IsRowFix (m - 1 - k) h) :
    ∃ b : GL (Fin m) (ZMod g), (∀ i l : Fin m, i < l → (b : Matrix (Fin m) (Fin m) (ZMod g)) i l = 0) ∧
      corner b = cyc g (m + 1) ^ k * h * (cyc g (m + 1) ^ k)⁻¹ := by sorry
