-- Prove2me | Theorems.hex_95.hex_e7.Thm_GlobalTheory_RowClose_isobaricCuspidalMultiplicityOne_of_twisted
-- name    : GlobalTheory.RowClose.isobaricCuspidalMultiplicityOne_of_twisted
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:54:18.649302+00:00
-- url     : https://prove2.me/theorems/95e7a510-b48b-575b-bfea-77e3ebe2e646
-- title:
--   Row Close: isobaric Cuspidal Multiplicity One of twisted
-- statement:
--   The Row Close construction uses the isobaric Cuspidal Multiplicity One of twisted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsobaricCuspidalMultiplicityOneOfTwisted.lean#L24-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsobaricCuspidalMultiplicityOneOfTwisted.lean#L24-L53

import Mathlib
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_f2.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsobaricCuspidalMultiplicityOneOfTwisted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.RowClose
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)

theorem GlobalTheory.RowClose.isobaricCuspidalMultiplicityOne_of_twisted : ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (N : NData R H what₂) (A : NAut N),
    GlobalTheory.RowTie.IsobaricRigid N A → GlobalTheory.RowCopy.IsobaricCuspidalStrongMultiplicityOne N A := by sorry
