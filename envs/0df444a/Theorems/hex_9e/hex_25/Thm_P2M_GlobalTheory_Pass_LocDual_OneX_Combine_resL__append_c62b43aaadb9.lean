-- Prove2me | Theorems.hex_9e.hex_25.Thm_P2M_GlobalTheory_Pass_LocDual_OneX_Combine_resL__append_c62b43aaadb9
-- name    : P2M_GlobalTheory_Pass_LocDual_OneX_Combine_resL__append_c62b43aaadb9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:13:02.589321+00:00
-- url     : https://prove2.me/theorems/9e254b80-82f4-5a3f-9540-226d621d971b
-- title:
--   P2 M Global Theory Pass Loc Dual One X Combine res L  append c62b43aaadb9: P2 M Global Theory Pass Loc Dual One X Combine res L  append c62b43aaadb9
-- statement:
--   The P2 M Global Theory Pass Loc Dual One X Combine res L  append c62b43aaadb9 construction uses the P2 M Global Theory Pass Loc Dual One X Combine res L  append c62b43aaadb9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CutCocFinsetCommon.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CutCocFinsetCommon.lean#L40-L42

import Mathlib
import Definitions.hex_04.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLStable
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitOfClosure
import Definitions.hex_f3.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentiallyCrystallineModuleEqCrystallineRestricStatement
import Definitions.hex_c4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CutCocFinsetCommon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition GlobalTheory.Pass.LocDual GlobalTheory.Pass.LocDual.OneX
noncomputable section
open GlobalTheory GlobalTheory.Pass GlobalTheory.Pass.LocDual GlobalTheory.Pass.LocDual.OneX GlobalTheory.Pass.LocDual.OneX.Combine
variable {O V ι Γ Q G C : Type} [CommRing O] [AddCommGroup V] [Module O V] [AddCommGroup Q] [Module O Q]

theorem P2M_GlobalTheory_Pass_LocDual_OneX_Combine_resL__append_c62b43aaadb9 {a₁ a₂ : ℕ} (v₁ : Fin a₁ → V) (v₂ : Fin a₂ → V) :
    resL₂ (O := O) a₁ a₂ (Fin.append v₁ v₂) = v₂ := by sorry

alias «GlobalTheory».«Pass».«LocDual».«OneX».«Combine».«resL₂_append» := P2M_GlobalTheory_Pass_LocDual_OneX_Combine_resL__append_c62b43aaadb9
