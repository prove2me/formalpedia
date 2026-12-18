-- Prove2me | Theorems.hex_7e.hex_37.Thm_UpperTheory_V_Af_GlobalFixedVectors_eLoc_eq
-- name    : UpperTheory.V.Af.GlobalFixedVectors.eLoc_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T10:59:06.634685+00:00
-- url     : https://prove2.me/theorems/7e379af7-8b3d-598e-be2e-1b1d61169759
-- title:
--   Global Fixed Vectors: e Loc eq
-- statement:
--   The Global Fixed Vectors construction uses the e Loc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TemperedLocalComponents/GlobFixed.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TemperedLocalComponents/GlobFixed.lean#L46-L52

import Definitions.hex_25.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Hypotheses2
import Definitions.hex_9b.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LocIsotypic
import Definitions.hex_bc.hex_3c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SubgroupFixed
import Definitions.hex_ce.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_GlobFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Filter Topology Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.GlobalFixedVectors
variable {F : Type} [Field F] [NumberField F] {n M : ℕ}

theorem UpperTheory.V.Af.GlobalFixedVectors.eLoc_eq (w : HeightOneSpectrum (𝓞 F)) (x : Ohat F) : eLoc w x = eLoc w 1 * x := by sorry
