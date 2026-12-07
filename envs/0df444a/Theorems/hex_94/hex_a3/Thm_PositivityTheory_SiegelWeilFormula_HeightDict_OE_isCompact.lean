-- Prove2me | Theorems.hex_94.hex_a3.Thm_PositivityTheory_SiegelWeilFormula_HeightDict_OE_isCompact
-- name    : PositivityTheory.SiegelWeilFormula.HeightDict.OE_isCompact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:31:58.441166+00:00
-- url     : https://prove2.me/theorems/94a3f75c-689d-502f-9bc6-f16c55b57824
-- title:
--   Height Dict: OE is Compact
-- statement:
--   The Height Dict construction uses the OE is Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/HeightLattices/IsModuleTopologyTens.lean#L51-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/HeightLattices/IsModuleTopologyTens.lean#L51-L65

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

theorem PositivityTheory.SiegelWeilFormula.HeightDict.OE_isCompact (v : HeightOneSpectrum (𝓞 F)) : IsCompact (OE E v : Set (v.adicCompletion F ⊗[F] E)) := by sorry
