-- Prove2me | Theorems.hex_c4.hex_29.Thm_GlobalTheory_T_tate_discrete_inertia_kummer_coboundary_bound
-- name    : GlobalTheory.T.tate_discrete_inertia_kummer_coboundary_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T17:08:26.735687+00:00
-- url     : https://prove2.me/theorems/c4291e84-fb07-540d-be59-389503008be5
-- title:
--   T: tate discrete inertia kummer coboundary bound
-- statement:
--   The T construction uses the tate discrete inertia kummer coboundary bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TateDiscreteInertiaKummerCoboundaryBoundStatement.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TateDiscreteInertiaKummerCoboundaryBoundStatement.lean#L8-L14

import Mathlib
import Definitions.hex_1b.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateDiscreteInertiaKummerCoboundaryBound
import Definitions.hex_92.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTLawAt
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_5e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateDiscreteInertiaKummerCoboundaryBoundStatement
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tate_discrete_inertia_kummer_coboundary_bound : ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∃ c : ℕ, ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A →
  ∀ (m k : ℕ), k ≤ m → ∀ (ζ ζ' : Ω), IsPrimitiveRoot ζ (l ^ m) → ζ' ^ (l ^ m) = ζ → ∀ o x : Ω, o ∈ A → x ∈ A →
  (∀ s ∈ Ine (F := ℚ) A, cycMod ℚ Ω l m s = 1 → s o = o) →
  (∀ s, s ∈ Ine (F := ℚ) A → cycMod ℚ Ω l m s = 1 → ∀ t : ZMod (l ^ m), s ζ' = ζ ^ t.val * ζ' →
    GlobalTheory.Glue.CgA A l k ((t.val : Ω) * o) (s x - x)) →
  GlobalTheory.Glue.CgA A l k ((l : Ω) ^ c * o) 0 := by sorry
