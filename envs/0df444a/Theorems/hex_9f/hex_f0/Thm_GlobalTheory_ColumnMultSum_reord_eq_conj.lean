-- Prove2me | Theorems.hex_9f.hex_f0.Thm_GlobalTheory_ColumnMultSum_reord_eq_conj
-- name    : GlobalTheory.ColumnMultSum.reord_eq_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:19:28.697184+00:00
-- url     : https://prove2.me/theorems/9ff0a550-04a2-5bd5-b9a0-32cb2e941afb
-- title:
--   Column Mult Sum: reord eq conj
-- statement:
--   The Column Mult Sum construction uses the reord eq conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReordEqConj.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReordEqConj.lean#L24-L33

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalProductMultiplicity
import Definitions.hex_9f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceBound
import Definitions.hex_ea.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReordEqConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links NumberField
open GlobalTheory GlobalTheory.ColumnMultSum
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.ColumnMultSum.reord_eq_conj {D : D7} {Pg : Finset (Pl D.host.E)} {r : ℕ} (π : Equiv.Perm (Fin r)) :
    ∃ w : G0 Pg r, ∀ g : G0 Pg r, reord π g = w * g * w⁻¹ := by sorry
