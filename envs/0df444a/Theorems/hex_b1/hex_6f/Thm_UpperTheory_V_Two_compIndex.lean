-- Prove2me | Theorems.hex_b1.hex_6f.Thm_UpperTheory_V_Two_compIndex
-- name    : UpperTheory.V.Two.compIndex
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:50:05.318707+00:00
-- url     : https://prove2.me/theorems/b16f54f7-4523-51e8-8527-9a049ba3144b
-- title:
--   Two: comp Index
-- statement:
--   The Two construction uses the comp Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/CompIndex.lean#L143-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/CompIndex.lean#L143-L233

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_bc.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_AbBasic
import Definitions.hex_6e.hex_8d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalAut
import Definitions.hex_bf.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_GalCharBasic
import Definitions.hex_05.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_LevChar
import Definitions.hex_d9.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_CompIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Two
open scoped Pointwise

theorem UpperTheory.V.Two.compIndex :
    ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (M : AbF) (e q d : ℕ) (E : Type) [Field E] [NumberField E] [Algebra E Ω], q.Prime → d.Prime → IsCompField M e q d E →
      levU 2 (abU Ω (base2 M q d)) (e + 2) ≤ galOf ℚ E Ω ∧ (levU 2 (abU Ω (base2 M q d)) (e + 2)).relIndex (galOf ℚ E Ω) ∣ 2 := by sorry
