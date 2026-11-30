-- Prove2me | Theorems.hex_5e.hex_90.Thm_P2M_MassDataMassesW_KCptW_tensMap_smul__f3e726224c95
-- name    : P2M_MassDataMassesW_KCptW_tensMap_smul__f3e726224c95
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:37:41.686839+00:00
-- url     : https://prove2.me/theorems/5e9009d6-67db-50a9-b842-c9fba88389db
-- title:
--   P2 M Mass Data Masses W KCpt W tens Map smul  f3e726224c95: P2 M Mass Data Masses W KCpt W tens Map smul  f3e726224c95
-- statement:
--   The P2 M Mass Data Masses W KCpt W tens Map smul  f3e726224c95 construction uses the P2 M Mass Data Masses W KCpt W tens Map smul  f3e726224c95 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/LatHat.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/LatHat.lean#L16-L21

import Definitions.hex_f6.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_IsCompactStabGLHat
import Definitions.hex_dc.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ProdFirstProjectionSmul
import Definitions.hex_17.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_LatHat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataMassesW MassDataMassesW.KCptW
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures MeasureTheory NumberField IsDedekindDomain
  Topology PI.AdicCompletionValuation MassDataLevelSSteps.LatTop MassDataLevelSSteps Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem P2M_MassDataMassesW_KCptW_tensMap_smul__f3e726224c95 {R R' : Type} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R'] (φ : R →ₐ[F] R')
    (c : R) (z : R ⊗[F] E) : tensMap (E := E) φ (c • z) = φ c • tensMap (E := E) φ z := by sorry

alias «MassDataMassesW».«KCptW».«tensMap_smul'» := P2M_MassDataMassesW_KCptW_tensMap_smul__f3e726224c95
