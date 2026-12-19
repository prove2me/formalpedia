-- Prove2me | Theorems.hex_69.hex_e9.Thm_UpperTheory_V_Z_Kato_Joint_Uo_iterate
-- name    : UpperTheory.V.Z.Kato.Joint.Uo_iterate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T17:23:12.391021+00:00
-- url     : https://prove2.me/theorems/69e9f25f-7fef-5d4d-b9fe-fdc9fba0cd8f
-- title:
--   Joint: Uo iterate
-- statement:
--   The Joint construction uses the Uo iterate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/FrobeniusHodgeTateLaws/SerEqZmOfParity.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/FrobeniusHodgeTateLaws/SerEqZmOfParity.lean#L12-L15

import Definitions.hex_17.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_SerVal
import Definitions.hex_66.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_SerEqZmOfParity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.EisM GlobalTheory.KummerEisensteinGalois
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Joint

theorem UpperTheory.V.Z.Kato.Joint.Uo_iterate {R : Type*} [CommRing R] (l m : ℕ) (f : ℕ → R) (i : ℕ) : (Uo l)^[m] f i = f (l ^ m * i) := by sorry
