-- Prove2me | Theorems.hex_82.hex_97.Thm_P2M_GlobalTheory_CompanionTheory_SW_Core_Scale___sub_0006aa9994e9
-- name    : P2M_GlobalTheory_CompanionTheory_SW_Core_Scale___sub_0006aa9994e9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:09:45.243239+00:00
-- url     : https://prove2.me/theorems/82970593-b343-5202-9f4a-2aaf91de6607
-- title:
--   P2 M Global Theory Companion Theory SW Core Scale   sub 0006aa9994e9: P2 M Global Theory Companion Theory SW Core Scale   sub 0006aa9994e9
-- statement:
--   The P2 M Global Theory Companion Theory SW Core Scale   sub 0006aa9994e9 construction uses the P2 M Global Theory Companion Theory SW Core Scale   sub 0006aa9994e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/AdelicHaarMeasureScaling.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/AdelicHaarMeasureScaling.lean#L37-L38

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_bc.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureScaling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.Scale
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_CompanionTheory_SW_Core_Scale___sub_0006aa9994e9 (r s : 𝓞 F) : ι r - ι s = ι (r - s) := by sorry

alias «GlobalTheory».«CompanionTheory».«SW».«Core».«Scale».«ι_sub» := P2M_GlobalTheory_CompanionTheory_SW_Core_Scale___sub_0006aa9994e9
