-- Prove2me | Theorems.hex_4e.hex_3c.Thm_GlobalTheory_TypeAsm_GramPf_phiV_smul
-- name    : GlobalTheory.TypeAsm.GramPf.phiV_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:39:22.750939+00:00
-- url     : https://prove2.me/theorems/4e3c618e-087b-506f-90aa-fe45d314aa65
-- title:
--   Gram Pf: phi V smul
-- statement:
--   The Gram Pf construction uses the phi V smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealPointGramMinorsAgreeProof.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealPointGramMinorsAgreeProof.lean#L47-L50

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_f8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopTermLem
import Definitions.hex_fb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointGramMinorsAgreeProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.L2.SG.KappaOffDiagonal
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.GramPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}

theorem GlobalTheory.TypeAsm.GramPf.phiV_smul (C : Choice X 1) (τ : D.what₂.Tau) (c : D.host.E) (x : (VS D).V) :
    GlobalTheory.TypeAsm.phiV C τ (c • x) = embS D τ c • GlobalTheory.TypeAsm.phiV C τ x := by sorry
