-- Prove2me | Theorems.hex_cb.hex_20.Thm_P2M_PositivityTheory_Rg_BcB_F_Tail_PExp_DlB_prod_zpow__7ada896d0a96
-- name    : P2M_PositivityTheory_Rg_BcB_F_Tail_PExp_DlB_prod_zpow__7ada896d0a96
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:48:04.510659+00:00
-- url     : https://prove2.me/theorems/cb20dbf6-6aa2-5f9b-8ab8-59d345f9e4ed
-- title:
--   P2 M Positivity Theory Rg Bc B F Tail PExp Dl B prod zpow  7ada896d0a96: P2 M Positivity Theory Rg Bc B F Tail PExp Dl B prod zpow  7ada896d0a96
-- statement:
--   The P2 M Positivity Theory Rg Bc B F Tail PExp Dl B prod zpow  7ada896d0a96 construction uses the P2 M Positivity Theory Rg Bc B F Tail PExp Dl B prod zpow  7ada896d0a96 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/LeOfAddNegOne.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/LeOfAddNegOne.lean#L35-L40

import Definitions.hex_63.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_ExpToSat
import Definitions.hex_c7.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueCardEqAbsNormStatement
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_b9.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LeOfAddNegOne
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.CuspRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.Tail.PExp PositivityTheory.Rg.BcB.F.Tail.PExp.DlB

theorem P2M_PositivityTheory_Rg_BcB_F_Tail_PExp_DlB_prod_zpow__7ada896d0a96 (a : ℝ) (ha : a ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by sorry

alias «PositivityTheory».«Rg».«BcB».«F».«Tail».«PExp».«DlB».«prod_zpow'» := P2M_PositivityTheory_Rg_BcB_F_Tail_PExp_DlB_prod_zpow__7ada896d0a96
