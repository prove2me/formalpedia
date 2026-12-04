-- Prove2me | Theorems.hex_b0.hex_1e.Thm_Formalism_FourierDecayAlt_P_PBL_sum_mem_of
-- name    : Formalism.FourierDecayAlt.P.PBL.sum_mem_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:49:48.703827+00:00
-- url     : https://prove2.me/theorems/b01e1ef2-19a5-5401-b22e-62a3d331a956
-- title:
--   PBL: sum mem of
-- statement:
--   The PBL construction uses the sum mem of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockOfChoices.lean#L266-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockOfChoices.lean#L266-L272

import Definitions.hex_11.hex_60.Def_Formalism_HermitianCurvature_StatementKB
import Definitions.hex_73.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfCauchySchwarz
import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
import Definitions.hex_1f.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Finset
open scoped ComplexConjugate ComplexOrder
noncomputable section
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (Dv : V → Prop) (Dw : W → Prop) (β : V → V → ℂ) (γ : W → W → ℂ) (π : V → W → ℂ)

theorem Formalism.FourierDecayAlt.P.PBL.sum_mem_of {X : Type} [AddCommGroup X] [Module ℂ X] (D : X → Prop) (h0 : D 0)
    (hadd : ∀ x y, D x → D y → D (x + y)) (hsmul : ∀ (c : ℂ) x, D x → D (c • x)) {α : Type} (Y : Finset α)
    (a : α → ℂ) (u : α → X) (hu : ∀ i, D (u i)) : D (∑ i ∈ Y, a i • u i) := by sorry
