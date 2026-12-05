-- Prove2me | Theorems.hex_62.hex_e1.Thm_CrystallineSemistableComparison_Onto_gen_pb
-- name    : CrystallineSemistableComparison.Onto.gen_pb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T22:57:56.266247+00:00
-- url     : https://prove2.me/theorems/62e1b8d4-bc50-5b85-b527-b39b2a6000c8
-- title:
--   Onto: gen pb
-- statement:
--   The Onto construction uses the gen pb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/GenPb.lean#L13-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/GenPb.lean#L13-L52

import Definitions.hex_3f.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_TowerRallisLemma
import Definitions.hex_3f.hex_73.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_GenPb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT

theorem CrystallineSemistableComparison.Onto.gen_pb {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M P : Model l K} (p₁ p₂ : P.X ⟶ M.X) (h₁ : p₁ ≫ M.p = P.p) (h₂ : p₂ ≫ M.p = P.p) (hP : IsPullback p₁ p₂ M.p M.p) : IsPullback (Model.genMap p₁ h₁) (Model.genMap p₂ h₂) M.q M.q := by sorry
