-- Prove2me | Theorems.hex_d2.hex_66.Thm_UpperTheory_V_Two_xDual_le_charOff
-- name    : UpperTheory.V.Two.xDual_le_charOff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:27:28.095135+00:00
-- url     : https://prove2.me/theorems/d266138b-bc46-49a1-9e31-4ac9ac3eb8a0
-- title:
--   Two: x Dual le char Off
-- statement:
--   The Two construction uses the x Dual le char Off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/ModulusAdjoinISqrtNegPrimes.lean#L79-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/ModulusAdjoinISqrtNegPrimes.lean#L79-L84

import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_79.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StmtFields
import Definitions.hex_2c.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_LemmaK
import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum
open scoped Pointwise
open UpperTheory UpperTheory.V
open UpperTheory.V.Two
variable (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
variable {F Ω}

theorem UpperTheory.V.Two.xDual_le_charOff (N N' : ℕ) (U : Subgroup (G F Ω)) (l : ℕ) :
    XDual N U (ZMod l) (ZMod l) ≤ CharOff U (ineOff F Ω N') l := by sorry
