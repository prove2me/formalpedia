-- Prove2me | Theorems.hex_65.hex_94.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_StellarLI_combo_notMem_span_4e07c1e1ec72
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_StellarLI_combo_notMem_span_4e07c1e1ec72
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:11:11.456134+00:00
-- url     : https://prove2.me/theorems/65943e92-d319-5caa-896a-85df2556a14e
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Stellar LI combo not Mem span 4e07c1e1ec72: P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Stellar LI combo not Mem span
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Stellar LI combo not Mem span 4e07c1e1ec72 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Stellar LI combo not Mem span 4e07c1e1ec72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ComboNotMemSpan.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ComboNotMemSpan.lean#L8-L17

import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_31.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ComboNotMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones.StellarLI

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_StellarLI_combo_notMem_span_4e07c1e1ec72 {V : Type} [AddCommGroup V] [Module ℚ V] {s : Set V} {p q : V} {a b : ℚ}
    (ha : a ≠ 0) (hp : p ∉ Submodule.span ℚ s) (hq : q ∈ Submodule.span ℚ s) :
    a • p + b • q ∉ Submodule.span ℚ s := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Cones».«StellarLI».«combo_notMem_span» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_StellarLI_combo_notMem_span_4e07c1e1ec72
