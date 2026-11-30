-- Prove2me | Theorems.hex_b4.hex_81.Thm_GlobalTheory_EigenPoint_mem_Z_and_cusp_of_steps
-- name    : GlobalTheory.EigenPoint.mem_Z_and_cusp_of_steps
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:03:02.024647+00:00
-- url     : https://prove2.me/theorems/b4810744-0167-588f-ad59-eca42d430eda
-- title:
--   Eigen Point: mem Z and cusp of steps
-- statement:
--   The Eigen Point construction uses the mem Z and cusp of steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConclusionG6OfAllParts.lean#L256-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConclusionG6OfAllParts.lean#L256-L260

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

theorem GlobalTheory.EigenPoint.mem_Z_and_cusp_of_steps : CentredStringDecomposition → PurityStringWeight → HeckeCharEqOfLAdicRealisation → MuChar → EigenCharTwist → ResCount → Numerics → Rest →
    ∀ D : D7, SumRepresentations.admitted D → RbEx D → SumRepresentations.ConclusionG6 D := by sorry
