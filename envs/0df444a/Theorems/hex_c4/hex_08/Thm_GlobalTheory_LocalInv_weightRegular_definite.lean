-- Prove2me | Theorems.hex_c4.hex_08.Thm_GlobalTheory_LocalInv_weightRegular_definite
-- name    : GlobalTheory.LocalInv.weightRegular_definite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:57:33.918896+00:00
-- url     : https://prove2.me/theorems/c40860d4-a931-57b2-a22e-abb1d03325cc
-- title:
--   Local Inv: weight Regular definite
-- statement:
--   The Local Inv construction uses the weight Regular definite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WeightRegularDefinite.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WeightRegularDefinite.lean#L9-L10

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_f4.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularDefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LocalInv
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain

theorem GlobalTheory.LocalInv.weightRegular_definite : ∀ (D : D7), GlobalTheory.LocalInv.WeightRegular D.nd D.naut := by sorry
