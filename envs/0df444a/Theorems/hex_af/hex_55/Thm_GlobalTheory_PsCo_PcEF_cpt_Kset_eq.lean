-- Prove2me | Theorems.hex_af.hex_55.Thm_GlobalTheory_PsCo_PcEF_cpt_Kset_eq
-- name    : GlobalTheory.PsCo.PcEF.cpt_Kset_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:42:25.676872+00:00
-- url     : https://prove2.me/theorems/af55225c-a36a-5c45-911a-6536ec3cb756
-- title:
--   Pc EF: cpt Kset eq
-- statement:
--   The Pc EF construction uses the cpt Kset eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactDiscreteSeriesOwnType.lean#L32-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactDiscreteSeriesOwnType.lean#L32-L47

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_41.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactDiscreteSeriesOwnType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF
open GlobalTheory.PsCo.PcEG
variable {n : ℕ}

theorem GlobalTheory.PsCo.PcEF.cpt_Kset_eq {ε : Fin n → Bool} (hc : ∀ a b, ε a = ε b) :
    Formalism.REAL.Kset ε = Formalism.MainNotions.S.UJset ε := by sorry
