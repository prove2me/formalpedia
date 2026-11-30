-- Prove2me | Theorems.hex_84.hex_ba.Thm_UpperTheory_Lit_Car_galois_statement_weak_of_full
-- name    : UpperTheory.Lit.Car.galois_statement_weak_of_full
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:52:48.928972+00:00
-- url     : https://prove2.me/theorems/84ba54ca-a5e6-4be3-8b9d-5c9e7c28abf2
-- title:
--   Car: galois statement weak of full
-- statement:
--   The Car construction uses the galois statement weak of full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CuspidalSupport/GaloisStatementWeakOfFull.lean#L111-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CuspidalSupport/GaloisStatementWeakOfFull.lean#L111-L114

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_32.hex_ff.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_GaloisStatementWeakOfFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Car
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
variable {N A}
variable (N A)

theorem UpperTheory.Lit.Car.galois_statement_weak_of_full (h : exists_galois_rep_local_global_compatible N A) : GaloisRepresentationsWeak N A := by sorry
