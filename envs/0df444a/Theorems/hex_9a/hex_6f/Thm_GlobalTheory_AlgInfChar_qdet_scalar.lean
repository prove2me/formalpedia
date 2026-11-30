-- Prove2me | Theorems.hex_9a.hex_6f.Thm_GlobalTheory_AlgInfChar_qdet_scalar
-- name    : GlobalTheory.AlgInfChar.qdet_scalar
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:05:27.557441+00:00
-- url     : https://prove2.me/theorems/9a6f0d8f-efc0-5780-92be-872d076432e1
-- title:
--   Alg Inf Char: qdet scalar
-- statement:
--   The Alg Inf Char construction uses the qdet scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L566-L571
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L566-L571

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
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]

theorem GlobalTheory.AlgInfChar.qdet_scalar (Ξ : AlgRep E a) (τ : E →+* ℂ) (u : ℂ) :
    ∃ c : ℂ, Formalism.REAL.qdet (dualE Ξ τ) u = c • (1 : Matrix (Fin Ξ.d) (Fin Ξ.d) ℂ) := by sorry
