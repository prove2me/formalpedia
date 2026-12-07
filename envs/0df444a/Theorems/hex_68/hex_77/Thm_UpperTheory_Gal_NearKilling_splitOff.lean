-- Prove2me | Theorems.hex_68.hex_77.Thm_UpperTheory_Gal_NearKilling_splitOff
-- name    : UpperTheory.Gal.NearKilling.splitOff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:27:41.130515+00:00
-- url     : https://prove2.me/theorems/687702be-a9b5-54b7-98b8-25b262fdba70
-- title:
--   Near Killing: split Off
-- statement:
--   The Near Killing construction uses the split Off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CharpolyFromTrace/SplitOff.lean#L17-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CharpolyFromTrace/SplitOff.lean#L17-L109

import Definitions.hex_2f.hex_d5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CharpolyFromTrace_KillTransferAlt
import Definitions.hex_e0.hex_90.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_ScalarOfCharpoly
import Definitions.hex_97.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilDeligneInductionPrinciple
import Definitions.hex_5d.hex_01.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CharpolyFromTrace_SplitOff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial
open GlobalTheory.WeilDeligne GlobalTheory.Cong UpperTheory.Gal.NearKilling

theorem UpperTheory.Gal.NearKilling.splitOff :
    SplitOff := by sorry
