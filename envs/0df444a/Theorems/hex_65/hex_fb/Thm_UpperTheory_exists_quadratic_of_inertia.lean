-- Prove2me | Theorems.hex_65.hex_fb.Thm_UpperTheory_exists_quadratic_of_inertia
-- name    : UpperTheory.exists_quadratic_of_inertia
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T12:00:03.992135+00:00
-- url     : https://prove2.me/theorems/65fb642d-3a6a-531b-a3d6-582b64d2202d
-- title:
--   Upper Theory: exists quadratic of inertia
-- statement:
--   The Upper Theory construction uses the exists quadratic of inertia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsQuadraticOfInertia.lean#L33-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsQuadraticOfInertia.lean#L33-L66

import Definitions.hex_d5.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealTransport_RealTransport
import Definitions.hex_f8.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_QuadraticTwists_ExQuad
import Definitions.hex_43.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_QuadraticTwists_EmbPadic
import Definitions.hex_53.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsQuadraticOfInertia
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Published
open UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Bc

theorem UpperTheory.exists_quadratic_of_inertia :
    UpperTheory.V.Af.Cr.QuadCM → UpperTheory.V.Af.Cr.ImagGen → UpperTheory.V.Af.Cr.IneRes → UpperTheory.V.Af.Cr.ExQuadR := by sorry
