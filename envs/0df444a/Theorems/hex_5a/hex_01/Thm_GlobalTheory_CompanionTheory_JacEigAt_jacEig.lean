-- Prove2me | Theorems.hex_5a.hex_01.Thm_GlobalTheory_CompanionTheory_JacEigAt_jacEig
-- name    : GlobalTheory.CompanionTheory.JacEigAt.jacEig
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T03:03:50.359079+00:00
-- url     : https://prove2.me/theorems/5a011918-3ca7-53cd-95fb-2de7eaf0e538
-- title:
--   Jac Eig At: jac Eig
-- statement:
--   The Jac Eig At construction uses the jac Eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardResidueEqQV.lean#L84-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardResidueEqQV.lean#L84-L116

import Mathlib
import Definitions.hex_5b.hex_94.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_PExpbSt
import Definitions.hex_ae.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkFiberStatement
import Definitions.hex_5a.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCharacterBlockValue
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfHasValueAtInfinite
import Definitions.hex_c7.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardResidueEqQV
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
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.SmGL GlobalTheory.BCT ValuativeRel
open PositivityTheory.Rg.BcB.F.Tail.BS
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.CompanionTheory.JacEigAt

theorem GlobalTheory.CompanionTheory.JacEigAt.jacEig : JacEig := by sorry
