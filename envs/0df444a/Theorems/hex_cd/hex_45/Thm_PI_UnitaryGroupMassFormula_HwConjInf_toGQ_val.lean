-- Prove2me | Theorems.hex_cd.hex_45.Thm_PI_UnitaryGroupMassFormula_HwConjInf_toGQ_val
-- name    : PI.UnitaryGroupMassFormula.HwConjInf.toGQ_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:03:13.350431+00:00
-- url     : https://prove2.me/theorems/cd45910e-30ce-47a9-b304-1d86dd07a557
-- title:
--   Hw Conj Inf: to GQ val
-- statement:
--   The Hw Conj Inf construction uses the to GQ val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/LongestElementTranspose.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/LongestElementTranspose.lean#L63-L65

import Definitions.hex_a2.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GlueStep
import Definitions.hex_29.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_LongestElementTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem PI.UnitaryGroupMassFormula.HwConjInf.toGQ_val (g : GL (Fin n) L) (hg : g ∈ GQ0 L n) :
    ((((toGQ g hg : GQ L n) : GAf L n) : GL (Fin n) (AL L)) : Matrix (Fin n) (Fin n) (AL L)) =
      g.val.map Algebra.TensorProduct.includeLeftRingHom := by sorry
