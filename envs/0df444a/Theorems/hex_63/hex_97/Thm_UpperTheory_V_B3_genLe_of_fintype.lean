-- Prove2me | Theorems.hex_63.hex_97.Thm_UpperTheory_V_B3_genLe_of_fintype
-- name    : UpperTheory.V.B3.genLe_of_fintype
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:53:43.164908+00:00
-- url     : https://prove2.me/theorems/639743c3-e36c-541a-a485-35fd2763799d
-- title:
--   B3: gen Le of fintype
-- statement:
--   The B3 construction uses the gen Le of fintype property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PlacesOfRationals/GenLeOfFintype.lean#L18-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PlacesOfRationals/GenLeOfFintype.lean#L18-L31

import Mathlib
import Definitions.hex_79.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StmtFields
import Definitions.hex_c2.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ClPullApply
import Definitions.hex_8a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt
import Definitions.hex_38.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PlacesOfRationals_GenLeOfFintype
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

theorem UpperTheory.V.B3.genLe_of_fintype {κ : Type} [Fintype κ] (x : κ → Γ) {r : ℕ} (h : Fintype.card κ ≤ r) :
    GenLe (Subgroup.closure (Set.range x)) r := by sorry
