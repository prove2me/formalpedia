-- Prove2me | Theorems.hex_66.hex_f1.Thm_GlobalTheory_EZ_Ext_ev_awO
-- name    : GlobalTheory.EZ.Ext.ev_awO
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:31:02.984166+00:00
-- url     : https://prove2.me/theorems/66f1c141-7abc-5315-8e79-1bf806c2afe8
-- title:
--   Ext: ev aw O
-- statement:
--   The Ext construction uses the ev aw O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPairPowerSumValue.lean#L274-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPairPowerSumValue.lean#L274-L277

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_ab.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPairPowerSumValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
universe u v
noncomputable section
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.Ext
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
variable (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
open GlobalTheory.EtC
variable (R : Type) [CommRing R]

theorem GlobalTheory.EZ.Ext.ev_awO (X : SimplicialObject Spc) (n a : ℕ) (ha : a ≤ n) :
    (ev ((freeBi R).obj X)).map (awO n a (n - a)) = (free R).map (awP X n a (n - a)) := by sorry
