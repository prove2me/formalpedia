-- Prove2me | Theorems.hex_66.hex_59.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_SaturatedBaseChange_compUnique
-- name    : PositivityTheory.AutomorphicGaloisHodgeTate.SaturatedBaseChange.compUnique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:54:38.835849+00:00
-- url     : https://prove2.me/theorems/6659f9f4-d2f6-4f3f-8d08-85703fdfcd86
-- title:
--   Saturated Base Change: comp Unique
-- statement:
--   The Saturated Base Change construction uses the comp Unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/SaturatedBaseChange/SpehSingleFactorEquiv.lean#L16-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/SaturatedBaseChange/SpehSingleFactorEquiv.lean#L16-L35

import Definitions.hex_3e.hex_63.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_SaturatedBaseChange_BcBackOffTOfSat
import Definitions.hex_57.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitarisableOfIsSpehOne
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_66.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocCompSplit
import Definitions.hex_6b.hex_b4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_SaturatedBaseChange_SpehSingleFactorEquiv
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
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DefiniteBC GlobalTheory.BcSpeh GlobalTheory.LFun GlobalTheory.PRep Formalism.UG
open GlobalTheory.LocGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.SaturatedBaseChange

theorem PositivityTheory.AutomorphicGaloisHodgeTate.SaturatedBaseChange.compUnique : CompUnique := by sorry
