-- Prove2me | Theorems.hex_b1.hex_06.Thm_GlobalTheory_CoefCoord_coe_eq_sum
-- name    : GlobalTheory.CoefCoord.coe_eq_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T14:58:50.521991+00:00
-- url     : https://prove2.me/theorems/b106d639-5270-520c-aa7e-2407863ed69f
-- title:
--   Coef Coord: coe eq sum
-- statement:
--   The Coef Coord construction uses the coe eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormLeOneOfIsIntegral.lean#L98-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormLeOneOfIsIntegral.lean#L98-L103

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ZetaSysUOfHalves
import Definitions.hex_b0.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfIsIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b7.hex_6f.Thm_Formalism_HermitianLattices_Ext_L3_integralBasisSpans_coe_eq_sum
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries
open GlobalTheory GlobalTheory.CoefCoord
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CoefCoord.coe_eq_sum {ι : Type} [Fintype ι] (c : Coef l) (b : Module.Basis ι ℤ_[l] c.O) (y : c.O) :
    (y : PadicAlgCl l) = ∑ i, ((b i : c.O) : PadicAlgCl l) * algebraMap ℤ_[l] (PadicAlgCl l) (b.repr y i) := by sorry
