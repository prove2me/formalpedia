-- Prove2me | Theorems.hex_b9.hex_ef.Thm_P2M_GlobalTheory_CompanionTheory_MatchId_isHecke_smul__3c5dca249463
-- name    : P2M_GlobalTheory_CompanionTheory_MatchId_isHecke_smul__3c5dca249463
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:41:20.606112+00:00
-- url     : https://prove2.me/theorems/b9ef19f3-1e38-5728-a8ef-4b94ba5068a8
-- title:
--   P2 M Global Theory Companion Theory Match Id is Hecke smul  3c5dca249463: P2 M Global Theory Companion Theory Match Id is Hecke smul  3c5dca249463
-- statement:
--   The P2 M Global Theory Companion Theory Match Id is Hecke smul  3c5dca249463 construction uses the P2 M Global Theory Companion Theory Match Id is Hecke smul  3c5dca249463 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatchingIdentityOf.lean#L115-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatchingIdentityOf.lean#L115-L117

import Mathlib
import Definitions.hex_55.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviMatchingWords_MatchLM
import Definitions.hex_42.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasCompactSupportTj
import Definitions.hex_73.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingTransferOf
import Definitions.hex_20.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingIdentityOf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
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
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MatchId
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {G : Type} [Group G] [TopologicalSpace G]

theorem P2M_GlobalTheory_CompanionTheory_MatchId_isHecke_smul__3c5dca249463 {L : Subgroup G} {f : G → ℂ} (c : ℂ) (h : IsHecke L f) : IsHecke L (c • f) := by sorry

alias «GlobalTheory».«CompanionTheory».«MatchId».«isHecke_smul'» := P2M_GlobalTheory_CompanionTheory_MatchId_isHecke_smul__3c5dca249463
