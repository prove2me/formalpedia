-- Prove2me | Theorems.hex_ab.hex_5c.Thm_GlobalTheory_Mem_Col2_exists_int_sub_div
-- name    : GlobalTheory.Mem.Col2.exists_int_sub_div
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:46:45.328241+00:00
-- url     : https://prove2.me/theorems/ab5cb7ba-355e-5ad6-82d5-f122ae96660f
-- title:
--   Col2: exists int sub div
-- statement:
--   The Col2 construction uses the exists int sub div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TameHeckeCharLocalEqInvTypeCharacter.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TameHeckeCharLocalEqInvTypeCharacter.lean#L28-L35

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalFractionsRepresentPrimeNormQuotient
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Definitions.hex_b1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharLocalEqInvTypeCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.SourceLatticeInvariance (DegOneUnram)
variable {E K : Type} [Field E] [NumberField E] [Field K]

theorem GlobalTheory.Mem.Col2.exists_int_sub_div {P : HeightOneSpectrum (𝓞 E)} (hP : DegOneUnram P) (D : ℕ) {xi a : E} (hxi : IntAt P xi)
    (ha : IntAt P ((qOf P : E) ^ D * a)) : ∃ b : ℤ, IntAt P (xi * a - (b : E) / (qOf P : E) ^ D) := by sorry
