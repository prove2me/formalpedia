-- Prove2me | Theorems.hex_c8.hex_f3.Thm_PositivityTheory_SiegelWeilFormula_KAway_algebraMap_AE_injective
-- name    : PositivityTheory.SiegelWeilFormula.KAway.algebraMap_AE_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:01:52.799012+00:00
-- url     : https://prove2.me/theorems/c8f3c181-3496-5d61-b7ce-4b8b72519669
-- title:
--   KAway: algebra Map AE injective
-- statement:
--   The KAway construction uses the algebra Map AE injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AwayActions/AlgebraMapAEInjective.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AwayActions/AlgebraMapAEInjective.lean#L12-L13

import Definitions.hex_91.hex_89.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_SumIdemMul
import Definitions.hex_02.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_AlgebraMapAEInjective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_32.hex_7d.Thm_GlobalTheory_VolHeckeCompare_algebraMap_AE_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KAway
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.SiegelWeilFormula.KAway.algebraMap_AE_injective : Function.Injective (algebraMap (AF F) (AE F E)) := by sorry
