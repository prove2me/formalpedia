-- Prove2me | Theorems.hex_50.hex_e3.Thm_UpperTheory_V_Af_conjK
-- name    : UpperTheory.V.Af.conjK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T12:49:30.049625+00:00
-- url     : https://prove2.me/theorems/50e3c4c4-f014-5865-b602-ee1ab8817558
-- title:
--   Af: conj K
-- statement:
--   The Af construction uses the conj K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TemperedLocalComponents/EventuallyNotMem.lean#L41-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TemperedLocalComponents/EventuallyNotMem.lean#L41-L55

import Definitions.hex_25.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Hypotheses2
import Definitions.hex_9b.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LocIsotypic
import Definitions.hex_4e.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConjSep
import Definitions.hex_dd.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_SatK
import Definitions.hex_2f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjOpInvolutive
import Definitions.hex_79.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DualIsConjOfIsCsd_cc7e0bf2c57fe70a
import Definitions.hex_73.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_EventuallyNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.ThetaPull
open UpperTheory.V.Af

theorem UpperTheory.V.Af.conjK :
    UpperTheory.V.Af.Hypotheses₂ → UpperTheory.V.Af.ConjK := by sorry
