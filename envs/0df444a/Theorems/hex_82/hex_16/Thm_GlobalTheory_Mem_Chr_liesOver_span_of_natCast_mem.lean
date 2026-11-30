-- Prove2me | Theorems.hex_82.hex_16.Thm_GlobalTheory_Mem_Chr_liesOver_span_of_natCast_mem
-- name    : GlobalTheory.Mem.Chr.liesOver_span_of_natCast_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T08:37:54.466782+00:00
-- url     : https://prove2.me/theorems/82165043-8e34-4f56-a66b-2ac91d05a965
-- title:
--   Chr: lies Over span of nat Cast mem
-- statement:
--   The Chr construction uses the lies Over span of nat Cast mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CompletelySplitPrimeHostPlaceProperties.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CompletelySplitPrimeHostPlaceProperties.lean#L17-L24

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open scoped Pointwise
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.Mem.Chr.liesOver_span_of_natCast_mem {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 L)) [P.IsPrime] (h : ((p : ℕ) : 𝓞 L) ∈ P) :
    P.LiesOver (Ideal.span {(p : ℤ)}) := by sorry
