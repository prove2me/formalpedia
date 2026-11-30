-- Prove2me | Theorems.hex_93.hex_1f.Thm_GlobalTheory_Et_TrivTors_sigmaFinSuccIso_hom_desc
-- name    : GlobalTheory.Et.TrivTors.sigmaFinSuccIso_hom_desc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:43:58.653789+00:00
-- url     : https://prove2.me/theorems/931f0abf-99f8-4f54-b253-b4ca25a15faf
-- title:
--   Triv Tors: sigma Fin Succ Iso hom desc
-- statement:
--   The Triv Tors construction uses the sigma Fin Succ Iso hom desc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteEtaleSurjectiveProj.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteEtaleSurjectiveProj.lean#L29-L37

import Mathlib
import Definitions.hex_58.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftZero
import Definitions.hex_45.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEtaleSurjectiveProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.Et.TrivTors
noncomputable section
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.TrivTors

theorem GlobalTheory.Et.TrivTors.sigmaFinSuccIso_hom_desc (V : Scheme.{0}) (k : ℕ) :
    (sigmaFinSuccIso V k).hom ≫ coprod.desc (𝟙 V) (Sigma.desc fun _ : Fin k => 𝟙 V) =
      Sigma.desc fun _ : Fin (k + 1) => 𝟙 V := by sorry
