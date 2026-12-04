-- Prove2me | Theorems.hex_95.hex_3c.Thm_PositivityTheory_ThK_SplitAsm_finRam_of
-- name    : PositivityTheory.ThK.SplitAsm.finRam_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:15:46.483482+00:00
-- url     : https://prove2.me/theorems/953cb143-6579-555f-b5d7-4e7e9d7253fa
-- title:
--   Split Asm: fin Ram of
-- statement:
--   The Split Asm construction uses the fin Ram of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/SplitFin.lean#L125-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/SplitFin.lean#L125-L164

import Definitions.hex_a7.hex_66.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitAsm
import Definitions.hex_0d.hex_de.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitFin
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitAsm
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip
open PositivityTheory.KCo PositivityTheory.ThK.SplitLoc PositivityTheory.ThK.SplitDict PositivityTheory.ThK ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
attribute [local instance] PositivityTheory.ThK.SplitAsm.measFv
attribute [local instance] PositivityTheory.ThK.SplitAsm.borelFv

theorem PositivityTheory.ThK.SplitAsm.finRam_of (hR : RamMaps) (hRN : RamNonzero) (hI : IndIrred) (hD : Dict) (hAU : ActsUniq) (hC : ChrFacts) :
    FinRam := by sorry
