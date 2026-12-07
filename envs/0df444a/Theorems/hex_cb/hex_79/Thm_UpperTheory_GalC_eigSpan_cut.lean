-- Prove2me | Theorems.hex_cb.hex_79.Thm_UpperTheory_GalC_eigSpan_cut
-- name    : UpperTheory.GalC.eigSpan_cut
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:36:59.305844+00:00
-- url     : https://prove2.me/theorems/cb79ac54-cc89-50df-ac62-d4ac1ca867d0
-- title:
--   Gal C: eig Span cut
-- statement:
--   The Gal C construction uses the eig Span cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/CompatibilityTiesEigenRestriction.lean#L73-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/CompatibilityTiesEigenRestriction.lean#L73-L84

import Definitions.hex_63.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_OptInEqSome
import Definitions.hex_ab.hex_4f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_CompatibilityTiesEigenRestriction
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
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial Alg
variable {D : D7} (c : CutD D)

theorem UpperTheory.GalC.eigSpan_cut {Q : PairedCharacterCondition.Pend D} (h : GlobalTheory.Pass.EigSpan Q) : GlobalTheory.Pass.EigSpan (pendCut c Q) := by sorry
