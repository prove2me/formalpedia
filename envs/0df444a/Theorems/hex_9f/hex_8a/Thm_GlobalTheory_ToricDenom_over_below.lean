-- Prove2me | Theorems.hex_9f.hex_8a.Thm_GlobalTheory_ToricDenom_over_below
-- name    : GlobalTheory.ToricDenom.over_below
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:51:34.370369+00:00
-- url     : https://prove2.me/theorems/9f8a2d70-eecc-455a-9e3b-0ef4d6f28df7
-- title:
--   Toric Denom: over below
-- statement:
--   The Toric Denom construction uses the over below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PlacesBelowSplitCoprimeConductorOfAdmissible.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PlacesBelowSplitCoprimeConductorOfAdmissible.lean#L36-L36

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_ee.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlacesBelowSplitCoprimeConductorOfAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions GlobalTheory.CMVal
open GlobalTheory GlobalTheory.ToricDenom

theorem GlobalTheory.ToricDenom.over_below {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) : Over P (below P) := by sorry
