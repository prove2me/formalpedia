-- Prove2me | Theorems.hex_c4.hex_d6.Thm_GlobalTheory_Mem_Top_Inh_exists_of_evG
-- name    : GlobalTheory.Mem.Top.Inh.exists_of_evG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:51:45.337695+00:00
-- url     : https://prove2.me/theorems/c4d6c629-2a6b-5a56-95d6-2b1a0611c0ae
-- title:
--   Inh: exists of ev G
-- statement:
--   The Inh construction uses the exists of ev G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/RecExGOfRecAtG.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/RecExGOfRecAtG.lean#L55-L58

import Mathlib
import Definitions.hex_63.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsMuIsRamified
import Definitions.hex_87.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WindowLower
import Definitions.hex_9e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DsPPosAndLower
import Definitions.hex_10.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardDvdCardGL
import Definitions.hex_e1.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RecExGOfRecAtG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain
open GlobalTheory.Mem.Top.Inh

theorem GlobalTheory.Mem.Top.Inh.exists_of_evG (hH : DC.HostExQ) (hLP : LevelPrime) (h2b : StandardLattice.SiegelMassRatioCM) {p : Ctx → Prop} (hp : EvG p) :
    ∃ (K : Ctx) (C5 c6 Cb : ℝ), K.Good C5 c6 Cb ∧ p K := by sorry
