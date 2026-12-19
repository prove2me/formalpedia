-- Prove2me | Theorems.hex_bd.hex_f6.Thm_GlobalTheory_HTTrace_cycMod_eq_one
-- name    : GlobalTheory.HTTrace.cycMod_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T17:06:35.832217+00:00
-- url     : https://prove2.me/theorems/bdf6991f-8c81-5a3c-a9f2-6dc1b5bf68e1
-- title:
--   HTTrace: cyc Mod eq one
-- statement:
--   The HTTrace construction uses the cyc Mod eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TateDiscreteInertiaKummerCoboundaryBound.lean#L20-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TateDiscreteInertiaKummerCoboundaryBound.lean#L20-L33

import Mathlib
import Definitions.hex_92.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTLawAt
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_c2.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedCongrAxLemmaOddPrimeStatement
import Definitions.hex_b2.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPolynomialInPrimitiveRootOfInertiaFixedStatement
import Definitions.hex_1b.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateDiscreteInertiaKummerCoboundaryBound
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_21.hex_3a.Thm_GlobalTheory_TameQuot_cycMod_eq_one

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
open GlobalTheory GlobalTheory.HTTrace

theorem GlobalTheory.HTTrace.cycMod_eq_one (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (m : ℕ) (hm : 1 ≤ m)
    (ζ : Ω) (hζ : IsPrimitiveRoot ζ (l ^ m)) (s : G ℚ Ω) (hsζ : s ζ = ζ) : cycMod ℚ Ω l m s = 1 := by sorry
