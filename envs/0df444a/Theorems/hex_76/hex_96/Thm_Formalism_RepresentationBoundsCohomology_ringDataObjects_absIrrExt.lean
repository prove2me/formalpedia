-- Prove2me | Theorems.hex_76.hex_96.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_absIrrExt
-- name    : Formalism.RepresentationBoundsCohomology.ringDataObjects.absIrrExt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:55:10.187368+00:00
-- url     : https://prove2.me/theorems/76969b39-2f5e-4b34-a3a1-ad591d8cad57
-- title:
--   ring Data Objects: abs Irr Ext
-- statement:
--   The ring Data Objects construction uses the abs Irr Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/AbsIrrOfSpan.lean#L139-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/AbsIrrOfSpan.lean#L139-L160

import Definitions.hex_53.hex_e4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_ChainFromPrimitiveData
import Definitions.hex_ae.hex_66.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_RingObjectsExist
import Definitions.hex_e2.hex_9c.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DeltaRing
import Definitions.hex_df.hex_b4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DensityPointOfCornerSimple
import Definitions.hex_9e.hex_d8.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_Density
import Definitions.hex_5d.hex_1d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_CornerSimple
import Definitions.hex_eb.hex_8c.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_MemCcIdealIffForall
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_6c.hex_5d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_AbsIrrOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.BR

theorem Formalism.RepresentationBoundsCohomology.ringDataObjects.absIrrExt : StatAbsIrrExt := by sorry
