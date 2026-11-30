-- Prove2me | Theorems.hex_a8.hex_da.Thm_GlobalTheory_HaarSectionProd_mul_inv_mem_frameFixer_of_agree_on_frame
-- name    : GlobalTheory.HaarSectionProd.mul_inv_mem_frameFixer_of_agree_on_frame
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:57:17.878459+00:00
-- url     : https://prove2.me/theorems/a8da007b-ad47-58ba-a436-366447c15370
-- title:
--   Haar Section Prod: mul inv mem frame Fixer of agree on frame
-- statement:
--   The Haar Section Prod construction uses the mul inv mem frame Fixer of agree on frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarFrameStabilizerLocalFixerSectionProduct.lean#L217-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarFrameStabilizerLocalFixerSectionProduct.lean#L217-L234

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_01.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_Closed
import Definitions.hex_b6.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSectionStatement
import Definitions.hex_de.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFlagDualBasis
import Definitions.hex_f9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalUnitaryGroupTuplesTopologicalFacts
import Definitions.hex_95.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NilpotentOfStrict
import Definitions.hex_7b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarFrameStabilizerLocalFixerSectionProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.HaarSectionProd
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}
variable (P : Frame E n r)
variable {P}

theorem GlobalTheory.HaarSectionProd.mul_inv_mem_frameFixer_of_agree_on_frame {g k : HA R σ J} (hk : k ∈ Ssub R σ J P)
    (h : ∀ b, lin R σ J g (ratV (F := F) R (F0 P b)) = lin R σ J k (ratV (F := F) R (F0 P b))) :
    g * k⁻¹ ∈ S0 R σ J P := by sorry
