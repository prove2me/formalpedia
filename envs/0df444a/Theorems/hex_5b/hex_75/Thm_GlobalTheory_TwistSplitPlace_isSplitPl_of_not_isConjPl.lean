-- Prove2me | Theorems.hex_5b.hex_75.Thm_GlobalTheory_TwistSplitPlace_isSplitPl_of_not_isConjPl
-- name    : GlobalTheory.TwistSplitPlace.isSplitPl_of_not_isConjPl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:54:27.057689+00:00
-- url     : https://prove2.me/theorems/5b751c70-66fd-523b-9da6-37eda73de576
-- title:
--   Twist Split Place: is Split Pl of not is Conj Pl
-- statement:
--   The Twist Split Place construction uses the is Split Pl of not is Conj Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSplitTwistPlaceOverProductCharacterRamifie.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSplitTwistPlaceOverProductCharacterRamifie.lean#L10-L14

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_9d.hex_57.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedLevel
import Definitions.hex_b0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitPlaceGood
import Definitions.hex_89.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSplitTwistPlaceOverProductCharacterRamifie
import Theorems.hex_87.hex_fd.Thm_GlobalTheory_FixedPlaceSplit_isSplitPl_of_not_isConjPl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.L2 Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwistSplitPlace

theorem GlobalTheory.TwistSplitPlace.isSplitPl_of_not_isConjPl (D : D7) (P : PlE D.host) (h : ¬ Formalism.IndefR.Lev.IsConjPl P P) : IsSplitPl D.host P := by sorry
