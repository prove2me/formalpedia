-- Prove2me | Theorems.hex_73.hex_e6.Thm_GlobalTheory_FlagSizeInv_ratIso_eq
-- name    : GlobalTheory.FlagSizeInv.ratIso_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:21:14.351541+00:00
-- url     : https://prove2.me/theorems/73e622c1-0115-5e86-9338-647e92db8230
-- title:
--   Flag Size Inv: rat Iso eq
-- statement:
--   The Flag Size Inv construction uses the rat Iso eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagGradedPieceSizesStabiliserMul.lean#L66-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagGradedPieceSizesStabiliserMul.lean#L66-L100

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_41.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsSatFlagOne
import Definitions.hex_be.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagGradedPieceSizesStabiliserMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.FlagSizeInv
open GlobalTheory.PointEquivariance

theorem GlobalTheory.FlagSizeInv.ratIso_eq (I : AutInst) (γ : GL (Fin I.n) I.E) (Λ N : Submodule (𝓞 I.E) (Fin I.n → I.E))
    (hΛ : ratIso I γ Λ = Λ) (hN : ∀ y, y ∈ N ↔ y ∈ Λ ∧ y ∈ Submodule.span I.E (N : Set (Fin I.n → I.E)))
    (h : ∀ y ∈ N, (γ : Matrix (Fin I.n) (Fin I.n) I.E) *ᵥ y ∈ Submodule.span I.E (N : Set (Fin I.n → I.E))) :
    ratIso I γ N = N := by sorry
