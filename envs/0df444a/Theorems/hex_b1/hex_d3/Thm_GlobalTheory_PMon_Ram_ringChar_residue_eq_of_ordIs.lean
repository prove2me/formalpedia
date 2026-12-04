-- Prove2me | Theorems.hex_b1.hex_d3.Thm_GlobalTheory_PMon_Ram_ringChar_residue_eq_of_ordIs
-- name    : GlobalTheory.PMon.Ram.ringChar_residue_eq_of_ordIs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:24:52.974852+00:00
-- url     : https://prove2.me/theorems/b1d334fc-dbaf-5028-9398-edba7009c98f
-- title:
--   Ram: ring Char residue eq of ord Is
-- statement:
--   The Ram construction uses the ring Char residue eq of ord Is property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UpperRamificationGroupOneEqTopOfExponentPrime.lean#L9-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UpperRamificationGroupOneEqTopOfExponentPrime.lean#L9-L27

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_9a.hex_d9.Def_GroundTheory_LocalFields_RamificationStructure
import Definitions.hex_0b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UpperRamificationGroupOneEqTopOfExponentPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Ram

theorem GlobalTheory.PMon.Ram.ringChar_residue_eq_of_ordIs (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (p e : ℕ) (hp : p.Prime) (he : 0 < e) (h : OrdIs F p e) :
    ringChar 𝓀[F] = p := by sorry
