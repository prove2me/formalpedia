-- Prove2me | Theorems.hex_8e.hex_54.Thm_GlobalTheory_EtaProduct_prod_etaInf_mul_abs
-- name    : GlobalTheory.EtaProduct.prod_etaInf_mul_abs
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:04:29.034309+00:00
-- url     : https://prove2.me/theorems/8e549321-6035-5914-8f53-1369597aeef9
-- title:
--   Eta Product: prod eta Inf mul abs
-- statement:
--   The Eta Product construction uses the prod eta Inf mul abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/QuadraticCharProductFormulaCMHost.lean#L160-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/QuadraticCharProductFormulaCMHost.lean#L160-L175

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_77.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaEqJacobiSym
import Definitions.hex_48.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitNormOfIsCoprime
import Definitions.hex_f5.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticCharProductFormulaCMHost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.EtaProduct
variable {F : Type} [Field F] [NumberField F]
variable (L : Type) [Field L] [NumberField L] [Algebra F L]

theorem GlobalTheory.EtaProduct.prod_etaInf_mul_abs [IsTotallyReal F] (a : Fˣ) :
    ((∏ w : InfinitePlace F, etaInf F w a : ℂˣ) : ℂ) * ((|Algebra.norm ℚ (a : F)| : ℚ) : ℂ) =
      ((Algebra.norm ℚ (a : F) : ℚ) : ℂ) := by sorry
