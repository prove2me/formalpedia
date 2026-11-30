-- Prove2me | Theorems.hex_5b.hex_7b.Thm_MassDataIdxStIm_card_nuG_zmod
-- name    : MassDataIdxStIm.card_nuG_zmod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:18:38.282144+00:00
-- url     : https://prove2.me/theorems/5b7b1996-b972-530c-a1d7-7adc6064ea26
-- title:
--   Mass Data Idx St Im: card nu G zmod
-- statement:
--   The Mass Data Idx St Im construction uses the card nu G zmod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/CardNuGZmod.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/CardNuGZmod.lean#L82-L85

import Definitions.hex_75.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_Block31OfBlocks
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_14.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CardNuGZmod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxStIm
open Matrix
open Formalism.DoubleCosetMeasures (IsUpUni upUniG)
open Formalism.FourierDecayAlt.S3 Formalism.L2.SG.TypedSets
variable {A : Type} [CommRing A] {r k : ℕ}

theorem MassDataIdxStIm.card_nuG_zmod (g : ℕ) [Fact g.Prime] (r k : ℕ) :
    Nat.card (nuG (ZMod g) r k) = nnC r k g * ukC k g := by sorry
