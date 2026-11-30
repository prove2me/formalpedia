-- Prove2me | Theorems.hex_7a.hex_89.Thm_P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
-- name    : P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:12:47.556435+00:00
-- url     : https://prove2.me/theorems/7a89b55a-6602-58e4-9847-f7a34627950b
-- title:
--   P2 M Global Theory Split Read Irr of Det   0c1eeb7f7a5b: P2 M Global Theory Split Read Irr of Det   0c1eeb7f7a5b
-- statement:
--   The P2 M Global Theory Split Read Irr of Det   0c1eeb7f7a5b construction uses the P2 M Global Theory Split Read Irr of Det   0c1eeb7f7a5b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ExistsReadingLaws.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ExistsReadingLaws.lean#L40-L41

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_19.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsParahoricVec
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsReadingLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitRead
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne GlobalTheory.ThetaExh GlobalTheory.RowTie GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
attribute [instance] Irr.acg Irr.mod
variable {k}

theorem P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b (n : ℕ) (χ : kˣ →* ℂˣ) (h : IsSmoothChar χ) :
    (Irr.ofDet n χ h).π = detRep (Fin n) χ := by sorry

alias «GlobalTheory».«SplitRead».«Irr».«ofDet_π» := P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b

attribute [defeq] P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
