-- Prove2me | Theorems.hex_4f.hex_e0.Thm_GlobalTheory_T_tame_ramified_type_at_place
-- name    : GlobalTheory.T.tame_ramified_type_at_place
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:09:58.403058+00:00
-- url     : https://prove2.me/theorems/4fe0b0e9-2645-596b-8516-34e9720db2e7
-- title:
--   T: tame ramified type at place
-- statement:
--   The T construction uses the tame ramified type at place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TameRamifiedTypeAtPlaceStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TameRamifiedTypeAtPlaceStatement.lean#L7-L8

import Mathlib
import Definitions.hex_28.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameRamifiedTypeAtPlace
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_97.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameRamifiedTypeAtPlaceStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tame_ramified_type_at_place : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (P : Pin hL D), ∀ S : Reading P.T, IsTrue P S → ∀ i w hw, (∀ k, w ∉ placesOver D.host.E (D.host.g k)) → GlobalTheory.SplitWeil.IsTame (S i w hw).mu → ¬ GlobalTheory.SplitWeil.IsUnram (S i w hw).mu → TypeTame S i w hw := by sorry
