-- Prove2me | Theorems.hex_bc.hex_2d.Thm_PI_MassDataKppVolLemmas_Cst_sum_apply
-- name    : PI.MassDataKppVolLemmas.Cst_sum_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:18:51.201671+00:00
-- url     : https://prove2.me/theorems/bc2d9803-2bf4-553e-92af-e855138383eb
-- title:
--   Mass Data Kpp Vol Lemmas: Cst sum apply
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Cst sum apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/CstNatCastApply.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/CstNatCastApply.lean#L57-L59

import Mathlib
import Definitions.hex_6b.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CompPiVLocGSame
import Definitions.hex_a3.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CstNatCastApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.TypedSets NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst)

theorem PI.MassDataKppVolLemmas.Cst_sum_apply {ι : Type} (s : Finset ι) (f : ι → Af I.F) (v : HeightOneSpectrum (𝓞 I.F)) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by sorry
