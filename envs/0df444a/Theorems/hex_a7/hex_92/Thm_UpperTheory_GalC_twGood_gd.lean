-- Prove2me | Theorems.hex_a7.hex_92.Thm_UpperTheory_GalC_twGood_gd
-- name    : UpperTheory.GalC.twGood_gd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T03:44:54.833814+00:00
-- url     : https://prove2.me/theorems/a79271b2-079e-5301-b5cf-55751ef713c4
-- title:
--   Gal C: tw Good gd
-- statement:
--   The Gal C construction uses the tw Good gd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/LinkNOfGd.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/LinkNOfGd.lean#L32-L34

import Definitions.hex_4f.hex_aa.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ExtraTr
import Definitions.hex_bf.hex_8e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_IsHeckeGaloisIff
import Definitions.hex_d7.hex_08.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_EvPowLeExp
import Definitions.hex_68.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleParametersFamilyConstStatement
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_84.hex_11.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_LinkNOfGd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField
variable {eps : ℝ}

theorem UpperTheory.GalC.twGood_gd (Fm : FamP eps) (c : ∀ x (i : Fm.Ix x), CutD (Fm.D x i)) (h : TwGood Fm) : TwGood (gd Fm c) := by sorry
