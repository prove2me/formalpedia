-- Prove2me | Theorems.hex_92.hex_c6.Thm_P2M_GlobalTheory_Mem_Chr_DetOrd_ordF_mul__6abcfac2e6ab
-- name    : P2M_GlobalTheory_Mem_Chr_DetOrd_ordF_mul__6abcfac2e6ab
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:59:13.233364+00:00
-- url     : https://prove2.me/theorems/92c6811a-d734-46f1-b1f6-18da677e81a0
-- title:
--   P2 M Global Theory Mem Chr Det Ord ord F mul  6abcfac2e6ab: P2 M Global Theory Mem Chr Det Ord ord F mul  6abcfac2e6ab
-- statement:
--   The P2 M Global Theory Mem Chr Det Ord ord F mul  6abcfac2e6ab construction uses the P2 M Global Theory Mem Chr Det Ord ord F mul  6abcfac2e6ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OrdFNonnegOfIsInteger.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OrdFNonnegOfIsInteger.lean#L16-L21

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_d2.hex_3d.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_CMIdealValuations_ProdMulLeDetIdeal
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdFNonnegOfIsInteger
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.DetOrd
variable {L : Type} [Field L] [NumberField L]

theorem P2M_GlobalTheory_Mem_Chr_DetOrd_ordF_mul__6abcfac2e6ab (w : HeightOneSpectrum (𝓞 L)) (a b : Lˣ) : ordF w (a * b) = ordF w a + ordF w b := by sorry

alias «GlobalTheory».«Mem».«Chr».«DetOrd».«ordF_mul'» := P2M_GlobalTheory_Mem_Chr_DetOrd_ordF_mul__6abcfac2e6ab
