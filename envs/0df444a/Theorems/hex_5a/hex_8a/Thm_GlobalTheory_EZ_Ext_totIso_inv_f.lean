-- Prove2me | Theorems.hex_5a.hex_8a.Thm_GlobalTheory_EZ_Ext_totIso_inv_f
-- name    : GlobalTheory.EZ.Ext.totIso_inv_f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:31:00.900481+00:00
-- url     : https://prove2.me/theorems/5a8a773d-4c79-523d-bd65-465c42bda411
-- title:
--   Ext: tot Iso inv f
-- statement:
--   The Ext construction uses the tot Iso inv f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPairPowerSumValue.lean#L233-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPairPowerSumValue.lean#L233-L233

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
variable [K.HasTotal (ComplexShape.down ℕ)] [(ext2 K).HasTotal (ComplexShape.up ℤ)]

theorem GlobalTheory.EZ.Ext.totIso_inv_f (n : ℤ) : (totIso K).inv.f n = invF K n := by sorry
