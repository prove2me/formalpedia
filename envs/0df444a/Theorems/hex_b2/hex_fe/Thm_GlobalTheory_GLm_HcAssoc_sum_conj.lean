-- Prove2me | Theorems.hex_b2.hex_fe.Thm_GlobalTheory_GLm_HcAssoc_sum_conj
-- name    : GlobalTheory.GLm.HcAssoc.sum_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:26:07.025453+00:00
-- url     : https://prove2.me/theorems/b2fea2c2-265c-5580-a3d3-6e9bd0be265c
-- title:
--   Hc Assoc: sum conj
-- statement:
--   The Hc Assoc construction uses the sum conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BlockParabolicProductExtendedByZeroAssoc.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BlockParabolicProductExtendedByZeroAssoc.lean#L28-L31

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
import Definitions.hex_7f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicProductExtendedByZeroAssoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.HcAssoc
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.HcAssoc.sum_conj {G : Type} [Group G] [Fintype G] (F F' : G → ℂ) (s x : G)
    (h : ∀ z, F z = F' (s⁻¹ * z * s)) : ∑ y, F (y⁻¹ * x * y) = ∑ y, F' (y⁻¹ * x * y) := by sorry
