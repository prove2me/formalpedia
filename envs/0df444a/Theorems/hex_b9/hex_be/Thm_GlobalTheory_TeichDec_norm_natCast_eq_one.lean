-- Prove2me | Theorems.hex_b9.hex_be.Thm_GlobalTheory_TeichDec_norm_natCast_eq_one
-- name    : GlobalTheory.TeichDec.norm_natCast_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T15:50:59.359153+00:00
-- url     : https://prove2.me/theorems/b9be10b6-1631-5f7b-bac4-719583e5c70d
-- title:
--   Teich Dec: norm nat Cast eq one
-- statement:
--   The Teich Dec construction uses the norm nat Cast eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TeichmullerDecompositionDirichletTwistedPower.lean#L66-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TeichmullerDecompositionDirichletTwistedPower.lean#L66-L69

import Mathlib
import Definitions.hex_5b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ChSumSubCMul
import Definitions.hex_0e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubOnePowThreeLe
import Definitions.hex_fe.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumUnitsPrimePowTeichmullerReindex
import Definitions.hex_26.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TeichmullerDecompositionDirichletTwistedPower
import Theorems.hex_5e.hex_21.Thm_GlobalTheory_HeckeVal_norm_natCast_eq_one
import Theorems.hex_61.hex_ba.Thm_GlobalTheory_LocalData_norm_natCast_eq_one
import Theorems.hex_61.hex_43.Thm_P2M_PI_PolydiscIntegrality__norm_natCast_eq_one_3f360323e265

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries GlobalTheory.KZ.Cmp
open GlobalTheory GlobalTheory.TeichDec
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.TeichDec.norm_natCast_eq_one {n : ℕ} (hn : ¬ l ∣ n) : ‖(n : ℤ_[l])‖ = 1 := by sorry
