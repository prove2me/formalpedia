-- Prove2me | Theorems.hex_d1.hex_fe.Thm_GlobalTheory_CompanionTheory_MacInvPf_macInvOf
-- name    : GlobalTheory.CompanionTheory.MacInvPf.macInvOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:09:26.875669+00:00
-- url     : https://prove2.me/theorems/d1fe64cd-3503-5985-8564-2b94889f5ab6
-- title:
--   Mac Inv Pf: mac Inv Of
-- statement:
--   The Mac Inv Pf construction uses the mac Inv Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MacdonaldInverseOf.lean#L41-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MacdonaldInverseOf.lean#L41-L59

import Mathlib
import Definitions.hex_9b.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviMatchingWords_SplitPlaceGeneratorPowers
import Definitions.hex_ae.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PLocComm
import Definitions.hex_88.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingSecondBlockOf
import Definitions.hex_98.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MacdonaldInverseOf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MacInvPf
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.MLM
open PositivityTheory.Rg.BcN.F2 (mconv LocOpUniformizer)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.MacInvPf.macInvOf : MacInvOf := by sorry
