-- Prove2me | Theorems.hex_a7.hex_13.Thm_GlobalTheory_AlgInfChar_laurent_mul
-- name    : GlobalTheory.AlgInfChar.laurent_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:05:51.833762+00:00
-- url     : https://prove2.me/theorems/a713a4b4-612a-516e-a3e4-b1d32ed6348c
-- title:
--   Alg Inf Char: laurent mul
-- statement:
--   The Alg Inf Char construction uses the laurent mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L290-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L290-L299

import Mathlib
import Definitions.hex_b4.hex_8e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__WignerVanishingGL_a065ac49061e0780
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.AlgInfChar.laurent_mul {f g : Multiplicative ℂ → ℂ} (hf : f ∈ laurent) (hg : g ∈ laurent) : f * g ∈ laurent := by sorry
