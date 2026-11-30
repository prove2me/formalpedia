-- Prove2me | Theorems.hex_70.hex_c2.Thm_GlobalTheory_CompanionTheory_InjRL_inRR_closed
-- name    : GlobalTheory.CompanionTheory.InjRL.inRR_closed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:12:11.262204+00:00
-- url     : https://prove2.me/theorems/70c28050-65d0-57a8-98ed-05a355971e7a
-- title:
--   Inj RL: in RR closed
-- statement:
--   The Inj RL construction uses the in RR closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InjectiveRestrictionOfBdsqVanish.lean#L427-L441
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InjectiveRestrictionOfBdsqVanish.lean#L427-L441

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_98.hex_2b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_WtProj
import Definitions.hex_31.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveRestrictionOfBdsqVanish
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InjRL
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD

theorem GlobalTheory.CompanionTheory.InjRL.inRR_closed {n : ℕ} {lev : Fin n → ℕ} (hm : Monotone lev) (l m k : Lt n) (hl : inRR lev l) (hm' : inRR lev m)
    (e : l.2.1.2 = m.2.1.1) (e1 : k.1 = xor l.1 m.1) (e2 : k.2.1 = (l.2.1.1, m.2.1.2)) : inRR lev k := by sorry
