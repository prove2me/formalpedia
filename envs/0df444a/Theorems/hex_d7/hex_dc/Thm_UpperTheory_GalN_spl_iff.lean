-- Prove2me | Theorems.hex_d7.hex_dc.Thm_UpperTheory_GalN_spl_iff
-- name    : UpperTheory.GalN.spl_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:44:39.827843+00:00
-- url     : https://prove2.me/theorems/d7dc47a9-50c1-5842-87ce-7ee0ef23ccc5
-- title:
--   Gal N: spl iff
-- statement:
--   The Gal N construction uses the spl iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/CuspAOfAb.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/CuspAOfAb.lean#L17-L27

import Definitions.hex_53.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_WeightsConj
import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified
import Definitions.hex_d1.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_CuspAOfAb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N
open GlobalTheory GlobalTheory.WeilDeligne UpperTheory.Lit.Car
open UpperTheory UpperTheory.GalN
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}

theorem UpperTheory.GalN.spl_iff (T : GlobalTheory.RowTie.WDTie N A) {w : PlE H} (c : G H.E N.Om → ℂ) (t : ℕ) (y : A.LP w) :
    Spl N A c t y ↔ SplW c t (T.e w y) := by sorry
