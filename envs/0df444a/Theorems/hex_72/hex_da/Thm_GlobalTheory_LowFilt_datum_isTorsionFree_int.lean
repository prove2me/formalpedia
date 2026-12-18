-- Prove2me | Theorems.hex_72.hex_da.Thm_GlobalTheory_LowFilt_datum_isTorsionFree_int
-- name    : GlobalTheory.LowFilt.datum_isTorsionFree_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T01:29:07.30232+00:00
-- url     : https://prove2.me/theorems/72dae7a9-1b15-55e7-9f03-516c0824987c
-- title:
--   Low Filt: datum is Torsion Free int
-- statement:
--   The Low Filt construction uses the datum is Torsion Free int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveModOfSurjectiveModOpposite.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveModOfSurjectiveModOpposite.lean#L17-L26

import Mathlib
import Definitions.hex_46.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivOfIsometryApply
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIntEqFinrankRingOfIntegersMul
import Definitions.hex_aa.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveModOfSurjectiveModOpposite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
noncomputable section
open GlobalTheory GlobalTheory.LowFilt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.LowFilt.datum_isTorsionFree_int (D : Datum H) : Module.IsTorsionFree ℤ D.La := by sorry
