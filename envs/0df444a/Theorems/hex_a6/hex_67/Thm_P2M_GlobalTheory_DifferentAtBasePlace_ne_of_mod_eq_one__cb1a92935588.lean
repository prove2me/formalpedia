-- Prove2me | Theorems.hex_a6.hex_67.Thm_P2M_GlobalTheory_DifferentAtBasePlace_ne_of_mod_eq_one__cb1a92935588
-- name    : P2M_GlobalTheory_DifferentAtBasePlace_ne_of_mod_eq_one__cb1a92935588
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:37:42.347477+00:00
-- url     : https://prove2.me/theorems/a667bc1e-5123-58c5-9940-002f7d3fa5f9
-- title:
--   P2 M Global Theory Different At Base Place ne of mod eq one  cb1a92935588: P2 M Global Theory Different At Base Place ne of mod eq one  cb1a92935588
-- statement:
--   The P2 M Global Theory Different At Base Place ne of mod eq one  cb1a92935588 construction uses the P2 M Global Theory Different At Base Place ne of mod eq one  cb1a92935588 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AuxiliaryPlaceNotDvdDifferentBaseField.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AuxiliaryPlaceNotDvdDifferentBaseField.lean#L12-L16

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassC0PrimeNotExceptional
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryPlaceNotDvdDifferentBaseField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField
open GlobalTheory.ChiGrid GlobalTheory.SqTop
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DifferentAtBasePlace

theorem P2M_GlobalTheory_DifferentAtBasePlace_ne_of_mod_eq_one__cb1a92935588 {p M k : ℕ} (hp : p % M = 1) (hk : k ∣ M) (hk1 : 1 < k) : p ≠ k := by sorry

alias «GlobalTheory».«DifferentAtBasePlace».«ne_of_mod_eq_one'» := P2M_GlobalTheory_DifferentAtBasePlace_ne_of_mod_eq_one__cb1a92935588
