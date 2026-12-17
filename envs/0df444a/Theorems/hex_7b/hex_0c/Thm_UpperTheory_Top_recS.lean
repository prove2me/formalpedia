-- Prove2me | Theorems.hex_7b.hex_0c.Thm_UpperTheory_Top_recS
-- name    : UpperTheory.Top.recS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:30:53.456026+00:00
-- url     : https://prove2.me/theorems/7b0c28c8-a152-51ee-8677-5c2a06d820e1
-- title:
--   Top: rec S
-- statement:
--   The Top construction uses the rec S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/ObjCTrue.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/ObjCTrue.lean#L30-L36

import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_39.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormPrimesAndLevelPrimeUnconditional
import Definitions.hex_79.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SmallPrimeOneOfPrimesRel
import Definitions.hex_c6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PrimesInProgressionsRelativeError
import Definitions.hex_a9.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WindowShareRequirementClosedFormProofStatement
import Definitions.hex_17.hex_53.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsObjectsOfAdmissibleTwistDatumStatement
import Definitions.hex_af.hex_30.Def_Development_AutomorphicArithmetic_CharacterBoxes_SmallestPrimePolynomialBound
import Definitions.hex_00.hex_ce.Def_Development_AutomorphicArithmetic_CharacterBoxes_HostWW
import Definitions.hex_0c.hex_3c.Def_Development_AutomorphicArithmetic_CharacterBoxes_KitS
import Definitions.hex_c7.hex_7f.Def_Development_AutomorphicArithmetic_CharacterBoxes_DesignS
import Definitions.hex_67.hex_8d.Def_Development_AutomorphicArithmetic_CharacterBoxes_ObjCTrue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc NumberField IsDedekindDomain
open UpperTheory UpperTheory.Top

theorem UpperTheory.Top.recS (QO : Par → ∀ D : D7, Obj D → Prop) (cT : ℝ → ℝ → ℝ) (hR : DC.MinkDiv → RecExP (fun κ => DQ.withQD (QO κ)))
    (hM : DC.MinkDiv) : ExD (clsP QO) cT := by sorry
