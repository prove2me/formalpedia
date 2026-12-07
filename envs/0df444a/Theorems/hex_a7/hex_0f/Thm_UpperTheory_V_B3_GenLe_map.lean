-- Prove2me | Theorems.hex_a7.hex_0f.Thm_UpperTheory_V_B3_GenLe_map
-- name    : UpperTheory.V.B3.GenLe.map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:54:29.290116+00:00
-- url     : https://prove2.me/theorems/a70f6f27-7f07-567e-a9b5-8de58479c22b
-- title:
--   Gen Le: map
-- statement:
--   The Gen Le construction uses the map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PlacesOfRationals/GenLeOfFintype.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PlacesOfRationals/GenLeOfFintype.lean#L37-L39

import Mathlib
import Definitions.hex_79.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StmtFields
import Definitions.hex_c2.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ClPullApply
import Definitions.hex_8a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt
import Definitions.hex_38.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PlacesOfRationals_GenLeOfFintype
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Kum
open UpperTheory UpperTheory.V UpperTheory.V.B3
variable {Γ : Type} [Group Γ]

theorem UpperTheory.V.B3.GenLe.map {Γ' : Type} [Group Γ'] {H : Subgroup Γ} {r : ℕ} (h : GenLe H r) (f : Γ →* Γ') : GenLe (H.map f) r := by sorry
