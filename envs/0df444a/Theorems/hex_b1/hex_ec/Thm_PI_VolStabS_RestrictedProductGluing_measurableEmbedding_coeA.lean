-- Prove2me | Theorems.hex_b1.hex_ec.Thm_PI_VolStabS_RestrictedProductGluing_measurableEmbedding_coeA
-- name    : PI.VolStabS.RestrictedProductGluing.measurableEmbedding_coeA
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:01:02.850137+00:00
-- url     : https://prove2.me/theorems/b1ece345-e41f-5632-b663-ef8a053d9364
-- title:
--   Restricted Product Gluing: measurable Embedding coe A
-- statement:
--   The Restricted Product Gluing construction uses the measurable Embedding coe A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/RPGlue.lean#L85-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/RPGlue.lean#L85-L92

import Mathlib
import Definitions.hex_40.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RestrProdSt
import Definitions.hex_db.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoPolish
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_84.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RPGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
  Topology Filter
open scoped TensorProduct RestrictedProduct
open PI.VolStabS.RestrictedProductGluing
open PositiveNearLattice
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  {M a d : ℕ} (b : Module.Basis (Fin d) F E)

theorem PI.VolStabS.RestrictedProductGluing.measurableEmbedding_coeA : MeasurableEmbedding (coeA (F := F)) := by sorry
