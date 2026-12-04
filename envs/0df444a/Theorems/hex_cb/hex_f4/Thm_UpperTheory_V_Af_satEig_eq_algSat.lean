-- Prove2me | Theorems.hex_cb.hex_f4.Thm_UpperTheory_V_Af_satEig_eq_algSat
-- name    : UpperTheory.V.Af.satEig_eq_algSat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:01:33.039992+00:00
-- url     : https://prove2.me/theorems/cbf4032a-612a-5e73-8f43-b46f91f6e643
-- title:
--   Af: sat Eig eq alg Sat
-- statement:
--   The Af construction uses the sat Eig eq alg Sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ConjSep.lean#L99-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ConjSep.lean#L99-L108

import Mathlib
import Definitions.hex_33.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HasCohomology
import Definitions.hex_4e.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConjSep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.LFun
open UpperTheory UpperTheory.V UpperTheory.V.Af

theorem UpperTheory.V.Af.satEig_eq_algSat {q : ℕ} (hq : q ≠ 0) (n : ℕ) (B : Multiset ℂˣ) (j : ℕ) :
    satEig q n B j = ((q : ℂ) ^ j.choose 2)⁻¹ * (algSat n q B).esymm j := by sorry
