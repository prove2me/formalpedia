-- Prove2me | Theorems.hex_d3.hex_af.Thm_UpperTheory_V_Af_exists_algSat_conj
-- name    : UpperTheory.V.Af.exists_algSat_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:17:57.288762+00:00
-- url     : https://prove2.me/theorems/d3af8808-65d9-5b86-b043-5114b4bb35a2
-- title:
--   Af: exists alg Sat conj
-- statement:
--   The Af construction uses the exists alg Sat conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ConjSep.lean#L118-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ConjSep.lean#L118-L125

import Mathlib
import Definitions.hex_33.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HasCohomology
import Definitions.hex_4e.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConjSep
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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

theorem UpperTheory.V.Af.exists_algSat_conj {q : ℕ} (hq : q ≠ 0) (n : ℕ) (σ : ℂ ≃+* ℂ) (B : Multiset ℂˣ) :
    ∃ B' : Multiset ℂˣ, algSat n q B' = (algSat n q B).map σ := by sorry
