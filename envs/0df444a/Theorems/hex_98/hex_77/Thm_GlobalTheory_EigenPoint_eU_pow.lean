-- Prove2me | Theorems.hex_98.hex_77.Thm_GlobalTheory_EigenPoint_eU_pow
-- name    : GlobalTheory.EigenPoint.eU_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:30:47.799629+00:00
-- url     : https://prove2.me/theorems/98770751-f4da-568d-8774-9a1abce2ad2e
-- title:
--   Eigen Point: e U pow
-- statement:
--   The Eigen Point construction uses the e U pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConclusionG6OfAllParts.lean#L86-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConclusionG6OfAllParts.lean#L86-L89

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_b6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHeckeGaloisQOfIsHeckeGalois
import Definitions.hex_8e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConclusionG6OfAllParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigenPoint
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
variable (D : D7) (i : D.nd.Loc)

theorem GlobalTheory.EigenPoint.eU_pow (g : G D.host.E D.nd.Om) (a : ℕ) :
    ((((eU D i)⁻¹ ^ a) g : (Qbar (D.nd.l i))ˣ) : Qbar (D.nd.l i)) = (epsQ D i g)⁻¹ ^ a := by sorry
