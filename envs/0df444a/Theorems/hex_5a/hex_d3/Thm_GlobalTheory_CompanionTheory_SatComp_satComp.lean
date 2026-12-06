-- Prove2me | Theorems.hex_5a.hex_d3.Thm_GlobalTheory_CompanionTheory_SatComp_satComp
-- name    : GlobalTheory.CompanionTheory.SatComp.satComp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:18:44.234455+00:00
-- url     : https://prove2.me/theorems/5ad3a904-2504-5c05-9a6a-df2988e091b0
-- title:
--   Sat Comp: sat Comp
-- statement:
--   The Sat Comp construction uses the sat Comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasSatakeOfIsSatVecGL.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasSatakeOfIsSatVecGL.lean#L41-L46

import Mathlib
import Definitions.hex_50.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_ArchBaseChangeOfHyp
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_c2.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSubquotSmIndCongr
import Definitions.hex_c5.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatakeOfIsLocComp
import Definitions.hex_7f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivOfSameSatakeParameters
import Definitions.hex_62.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasSatakeOfIsSatVecGL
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
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.CompanionTheory.SatComp

theorem GlobalTheory.CompanionTheory.SatComp.satComp : SatComp := by sorry
