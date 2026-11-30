-- Prove2me | Theorems.hex_bd.hex_22.Thm_GlobalTheory_T_localSpanOfLatticeAtPlace_eq_for_almost_all_places
-- name    : GlobalTheory.T.localSpanOfLatticeAtPlace_eq_for_almost_all_places
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:23:07.982736+00:00
-- url     : https://prove2.me/theorems/bd22de86-f52e-48b2-afe2-ecb2d05e44d1
-- title:
--   T: local Span Of Lattice At Place eq for almost all places
-- statement:
--   The T construction uses the local Span Of Lattice At Place eq for almost all places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalSpanOfLatticeAtPlaceEqForAlmostAllPlacesStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalSpanOfLatticeAtPlaceEqForAlmostAllPlacesStatement.lean#L8-L9

import Mathlib
import Definitions.hex_73.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalSpanOfLatticeAtPlaceEqForAlmostAllPlaces
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_83.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalSpanOfLatticeAtPlaceEqForAlmostAllPlacesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.localSpanOfLatticeAtPlace_eq_for_almost_all_places : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ) (L M : Submodule (𝓞 E) (Fin n → E)), IsLat L → IsLat M → {v : HeightOneSpectrum (𝓞 F) | loc v L ≠ loc v M}.Finite := by sorry
