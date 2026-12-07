-- Prove2me | Theorems.hex_8b.hex_c2.Thm_PositivityTheory_SiegelWeilFormula_HeightDict_lat_isCO
-- name    : PositivityTheory.SiegelWeilFormula.HeightDict.lat_isCO
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:32:10.815557+00:00
-- url     : https://prove2.me/theorems/8bc20dcd-2b42-5504-a9a0-bee89c00af45
-- title:
--   Height Dict: lat is CO
-- statement:
--   The Height Dict construction uses the lat is CO property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/HeightLattices/IsModuleTopologyTens.lean#L89-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/HeightLattices/IsModuleTopologyTens.lean#L89-L94

import Definitions.hex_d1.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_InFrameForm
import Definitions.hex_eb.hex_40.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HeightLattices_VolImageMulVec
import Definitions.hex_3d.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_AdeleLC
import Definitions.hex_4a.hex_23.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HeightLattices_IsModuleTopologyTens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PositivityTheory.SiegelWeilFormula.KWhit.Ht
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.HeightDict
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.SiegelWeilFormula.HeightDict.lat_isCO (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) : Gen.IsCO (lat E v n) := by sorry
