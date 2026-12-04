-- Prove2me | Theorems.hex_83.hex_23.Thm_P2M_GlobalTheory_SplitPlaceOver_host_conj_eq__c513b093a2e2
-- name    : P2M_GlobalTheory_SplitPlaceOver_host_conj_eq__c513b093a2e2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:32:38.436575+00:00
-- url     : https://prove2.me/theorems/83230921-217d-578b-9cfa-4201b1bac759
-- title:
--   P2 M Global Theory Split Place Over host conj eq  c513b093a2e2: P2 M Global Theory Split Place Over host conj eq  c513b093a2e2
-- statement:
--   The P2 M Global Theory Split Place Over host conj eq  c513b093a2e2 construction uses the P2 M Global Theory Split Place Over host conj eq  c513b093a2e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EqOrIsConjPlaceOfOverSplitPlace.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EqOrIsConjPlaceOfOverSplitPlace.lean#L9-L11

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitExEveryDatum
import Definitions.hex_a8.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOrIsConjPlaceOfOverSplitPlace
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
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
open GlobalTheory GlobalTheory.SplitPlaceOver

theorem P2M_GlobalTheory_SplitPlaceOver_host_conj_eq__c513b093a2e2 (D : D7) (x : D.host.E) : D.host.conj x = IsCMField.complexConj D.host.E x := by sorry

alias «GlobalTheory».«SplitPlaceOver».«host_conj_eq'» := P2M_GlobalTheory_SplitPlaceOver_host_conj_eq__c513b093a2e2
