-- Prove2me | Theorems.hex_d2.hex_ab.Thm_GlobalTheory_Mem_Top_Bl_OnePrimeEach_sel_underK
-- name    : GlobalTheory.Mem.Top.Bl.OnePrimeEach.sel_underK
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T11:45:07.458008+00:00
-- url     : https://prove2.me/theorems/d2ab13ed-dcf6-5ac1-8447-7b9b03d67af4
-- title:
--   One Prime Each: sel under K
-- statement:
--   The One Prime Each construction uses the sel under K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHalfSelectionSplitPlacesBase.lean#L81-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHalfSelectionSplitPlacesBase.lean#L81-L81

import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_87.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemPvSet
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_30.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHalfSelectionSplitPlacesBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.OnePrimeEach
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)

theorem GlobalTheory.Mem.Top.Bl.OnePrimeEach.sel_underK (v : HeightOneSpectrum (𝓞 H.F)) : (sel H v).under (𝓞 H.K) = primeK H (ratP H v) := by sorry
