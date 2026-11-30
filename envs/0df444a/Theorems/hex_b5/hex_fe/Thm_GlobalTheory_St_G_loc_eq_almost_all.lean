-- Prove2me | Theorems.hex_b5.hex_fe.Thm_GlobalTheory_St_G_loc_eq_almost_all
-- name    : GlobalTheory.St.G.loc_eq_almost_all
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:19:45.833209+00:00
-- url     : https://prove2.me/theorems/b5fed8be-7d10-5243-a9a9-05b6d1de9d3f
-- title:
--   G: loc eq almost all
-- statement:
--   The G construction uses the loc eq almost all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalSpanOfLatticeAtPlaceEqForAlmostAllPlaces.lean#L105-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalSpanOfLatticeAtPlaceEqForAlmostAllPlaces.lean#L105-L125

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_9d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntSmulIsIntegral
import Definitions.hex_73.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalSpanOfLatticeAtPlaceEqForAlmostAllPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G

theorem GlobalTheory.St.G.loc_eq_almost_all : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (n : ℕ) (L M : Submodule (𝓞 E) (Fin n → E)), IsLat L → IsLat M →
    {v : HeightOneSpectrum (𝓞 F) | loc v L ≠ loc v M}.Finite := by sorry
