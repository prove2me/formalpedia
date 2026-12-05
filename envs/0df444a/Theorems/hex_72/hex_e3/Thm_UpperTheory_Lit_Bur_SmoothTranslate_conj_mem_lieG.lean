-- Prove2me | Theorems.hex_72.hex_e3.Thm_UpperTheory_Lit_Bur_SmoothTranslate_conj_mem_lieG
-- name    : UpperTheory.Lit.Bur.SmoothTranslate.conj_mem_lieG
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:20:20.189227+00:00
-- url     : https://prove2.me/theorems/72e3187f-c380-51f0-92d0-33e052d7312e
-- title:
--   Smooth Translate: conj mem lie G
-- statement:
--   The Smooth Translate construction uses the conj mem lie G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/SmoothVecStableUnderUnitaryGroup.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/SmoothVecStableUnderUnitaryGroup.lean#L10-L23

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_be.hex_4d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_SmoothVecStableUnderUnitaryGroup
import Theorems.hex_fd.hex_1c.Thm_GlobalTheory_SmVec_conj_mem_lieG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.SmoothTranslate

theorem UpperTheory.Lit.Bur.SmoothTranslate.conj_mem_lieG {n : ℕ} {J g X : Matrix (Fin n) (Fin n) ℂ} (hu : IsUnit g) (hg : g ∈ Formalism.QuantumDeterminants.UH J)
    (hX : X ∈ lieG J) : g⁻¹ * X * g ∈ lieG J := by sorry
