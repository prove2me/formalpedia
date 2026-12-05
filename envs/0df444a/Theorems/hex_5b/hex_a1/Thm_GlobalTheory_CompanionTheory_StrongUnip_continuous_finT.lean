-- Prove2me | Theorems.hex_5b.hex_a1.Thm_GlobalTheory_CompanionTheory_StrongUnip_continuous_finT
-- name    : GlobalTheory.CompanionTheory.StrongUnip.continuous_finT
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:05:14.701232+00:00
-- url     : https://prove2.me/theorems/5ba129e0-06ae-5f5a-94d7-de3e2230308c
-- title:
--   Strong Unip: continuous fin T
-- statement:
--   The Strong Unip construction uses the continuous fin T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactModNearOfFiltration.lean#L259-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactModNearOfFiltration.lean#L259-L260

import Mathlib
import Definitions.hex_72.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodConstOfAniso
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CocompactOfMemIffAdelic
import Definitions.hex_2b.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_CondStd
import Definitions.hex_cf.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactModNearOfFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Topology GlobalTheory.UnipFlagCore
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StrongUnip
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open Formalism.UG (cT cT_mul)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.StrongUnip.continuous_finT : Continuous (finT (F := F) (E := E)) := by sorry
