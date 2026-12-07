-- Prove2me | Theorems.hex_50.hex_7b.Thm_GlobalTheory_NormRatio_std_mass_ne_zero
-- name    : GlobalTheory.NormRatio.std_mass_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:25:13.288393+00:00
-- url     : https://prove2.me/theorems/507bb5e6-979d-5642-bed8-b5f6f900c58a
-- title:
--   Norm Ratio: std mass ne zero
-- statement:
--   The Norm Ratio construction uses the std mass ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StdMassNeZero.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StdMassNeZero.lean#L11-L25

import Mathlib
import Definitions.hex_2d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModModT
import Definitions.hex_35.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryRationalConjIntersectionCardDvdInvariant
import Definitions.hex_1e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetClassesFiniteCardLe
import Definitions.hex_71.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdMassNeZero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum GlobalTheory.NormRatio
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.NormRatio

theorem GlobalTheory.NormRatio.std_mass_ne_zero : ∀ (D : D7) (N : ℕ), mass D N ≠ 0 := by sorry
