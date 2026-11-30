-- Prove2me | Theorems.hex_d6.hex_a5.Thm_UpperTheory_V_Two_XRk_mono
-- name    : UpperTheory.V.Two.XRk.mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:26:03.243059+00:00
-- url     : https://prove2.me/theorems/d6a5f42e-32db-5eaf-9252-b3c83c5a0d37
-- title:
--   XRk: mono
-- statement:
--   The XRk construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/ModulusAdjoinISqrtNegPrimes.lean#L86-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/ModulusAdjoinISqrtNegPrimes.lean#L86-L87

import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_79.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StmtFields
import Definitions.hex_2c.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_LemmaK
import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Theorems.hex_ca.hex_0c.Thm_UpperTheory_Top_VVle_mono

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

theorem UpperTheory.V.Two.XRk.mono {l N : ℕ} {U : Subgroup (G F Ω)} {r r' : ℕ} (hl : 0 < l) (h : XRk l N U r) (hr : r ≤ r') : XRk l N U r' := by sorry
