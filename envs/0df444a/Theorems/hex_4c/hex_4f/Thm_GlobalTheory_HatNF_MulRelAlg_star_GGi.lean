-- Prove2me | Theorems.hex_4c.hex_4f.Thm_GlobalTheory_HatNF_MulRelAlg_star_GGi
-- name    : GlobalTheory.HatNF.MulRelAlg.star_GGi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:58:33.011139+00:00
-- url     : https://prove2.me/theorems/4c4fd625-838a-5a93-a3f0-c3b4556150d4
-- title:
--   Mul Rel Alg: star GGi
-- statement:
--   The Mul Rel Alg construction uses the star GGi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConnectionMulRelOfEntryRelations.lean#L69-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConnectionMulRelOfEntryRelations.lean#L69-L75

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_f6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConnectionMulRelOfEntryRelations
import Theorems.hex_b1.hex_37.Thm_Formalism_FourierDecayAlt_P_Fr5_star_GGi
import Theorems.hex_a2.hex_01.Thm_Formalism_FourierDecayAlt_P_Fr8_star_GGi
import Theorems.hex_8a.hex_c4.Thm_Formalism_FourierDecayAlt_P_Fr9_star_GGi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.MulRelAlg
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]

theorem GlobalTheory.HatNF.MulRelAlg.star_GGi [StarModule ℂ A] {r : ℕ} (L : LevelData A r) (h : IsStarLevel L) : star L.GGi = L.GGi := by sorry
