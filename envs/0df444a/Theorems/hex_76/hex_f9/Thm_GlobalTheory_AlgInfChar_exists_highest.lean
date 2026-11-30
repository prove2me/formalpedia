-- Prove2me | Theorems.hex_76.hex_f9.Thm_GlobalTheory_AlgInfChar_exists_highest
-- name    : GlobalTheory.AlgInfChar.exists_highest
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:05:48.516133+00:00
-- url     : https://prove2.me/theorems/76f96044-e365-5077-b097-5299d24ad034
-- title:
--   Alg Inf Char: exists highest
-- statement:
--   The Alg Inf Char construction uses the exists highest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L84-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L84-L123

import Mathlib
import Definitions.hex_b4.hex_8e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__WignerVanishingGL_a065ac49061e0780
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Topology GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WignerGL
open GlobalTheory GlobalTheory.AlgInfChar
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem GlobalTheory.AlgInfChar.exists_highest [Nontrivial V] (n : ℕ) (F : Fin n → Fin n → Module.End ℂ V) (hF : Formalism.REAL.GlRel F) :
    ∃ (ν : Fin n → ℂ) (v : V), v ≠ 0 ∧ Formalism.REAL.IsHW F ν v ∧ ∀ i j, i < j → ∃ m : ℕ, ν i - ν j = (m : ℂ) := by sorry
