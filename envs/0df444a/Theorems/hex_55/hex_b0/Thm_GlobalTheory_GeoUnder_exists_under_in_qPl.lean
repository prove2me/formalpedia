-- Prove2me | Theorems.hex_55.hex_b0.Thm_GlobalTheory_GeoUnder_exists_under_in_qPl
-- name    : GlobalTheory.GeoUnder.exists_under_in_qPl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:55:26.377753+00:00
-- url     : https://prove2.me/theorems/55b06ed3-5923-5853-acb4-53a7fdda05eb
-- title:
--   Geo Under: exists under in q Pl
-- statement:
--   The Geo Under construction uses the exists under in q Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsRealSubfieldPlaceInRamifiedSet.lean#L8-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsRealSubfieldPlaceInRamifiedSet.lean#L8-L28

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_ba.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRealSubfieldPlaceInRamifiedSet
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.GeoUnder

theorem GlobalTheory.GeoUnder.exists_under_in_qPl : ∀ (D : D7) (χ : HChar D.host.E) (w : PlE D.host), (∀ k, w ∉ placesOver D.host.E (D.host.g k)) → ¬ χ.UnrAt w → ∃ v, NG.OverPl w v ∧ v ∈ qPl D χ := by sorry
