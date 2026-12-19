-- Prove2me | Theorems.hex_d6.hex_82.Thm_GlobalTheory_RecConj_eval_mem
-- name    : GlobalTheory.RecConj.eval_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T18:59:53.230617+00:00
-- url     : https://prove2.me/theorems/d682b704-5fb4-5f74-a370-a1d66be4f140
-- title:
--   Rec Conj: eval mem
-- statement:
--   The Rec Conj construction uses the eval mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RecipConj.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RecipConj.lean#L35-L38

import Mathlib
import Definitions.hex_92.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTLawAt
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_3b.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_KumValUnique
import Definitions.hex_c1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCochainEqDlogExplicitReciprocityStatement
import Definitions.hex_96.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RecipConj
import Theorems.hex_24.hex_9a.Thm_Formalism_MainNotions_LatticeVariant_Pack_eval
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ
open scoped Matrix
open GlobalTheory GlobalTheory.RecConj
open Polynomial

theorem GlobalTheory.RecConj.eval_mem {Ω : Type} [Field Ω] (A : ValuationSubring Ω) (P : Polynomial Ω) (hP : ∀ i, P.coeff i ∈ A) {y : Ω}
    (hy : y ∈ A) : P.eval y ∈ A := by sorry
