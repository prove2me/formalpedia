-- Prove2me | Theorems.hex_4b.hex_f4.Thm_GlobalTheory_Mem_GJInhab_exists_noJet
-- name    : GlobalTheory.Mem.GJInhab.exists_noJet
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:35:44.035447+00:00
-- url     : https://prove2.me/theorems/4bf47bae-6abc-5fae-ab45-0cee39ab5d0f
-- title:
--   GJInhab: exists no Jet
-- statement:
--   The GJInhab construction uses the exists no Jet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InhabitedStage.lean#L64-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InhabitedStage.lean#L64-L69

import Mathlib
import Definitions.hex_65.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ResCharThetaJetPlaceDegOne
import Definitions.hex_68.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsAllLifts
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_88.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConstMapInjective
import Definitions.hex_e9.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaarStatement
import Definitions.hex_f6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InhabitedStage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.GJInhab
open Formalism.BasicNotions NumberField IsDedekindDomain

theorem GlobalTheory.Mem.GJInhab.exists_noJet (B : Base) (C : Cols B) (cd : CDHaar) :
    ∃ J : GJStage B C, J.cd = cd ∧ J.vol = baseVol B J.cd ∧ J.jet = noJet B.host ∧
      ∀ u w h, (J.gat u w h).FinClasses := by sorry
