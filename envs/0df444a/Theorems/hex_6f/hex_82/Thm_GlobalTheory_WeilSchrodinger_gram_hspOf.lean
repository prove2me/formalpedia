-- Prove2me | Theorems.hex_6f.hex_82.Thm_GlobalTheory_WeilSchrodinger_gram_hspOf
-- name    : GlobalTheory.WeilSchrodinger.gram_hspOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:12:38.508286+00:00
-- url     : https://prove2.me/theorems/6f82af6b-9629-5428-a515-04e512ea3b19
-- title:
--   Weil Schrodinger: gram hsp Of
-- statement:
--   The Weil Schrodinger construction uses the gram hsp Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramHspOf.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramHspOf.lean#L38-L46

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_f2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramHspOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open GlobalTheory GlobalTheory.WeilSchrodinger
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}

theorem GlobalTheory.WeilSchrodinger.gram_hspOf {k : ℕ} (G : Matrix (Fin k) (Fin k) D.host.E) (herm : (sesq D G).IsSymm)
    (nd : (sesq D G).Nondegenerate) (L : Submodule (𝓞 D.host.E) (Fin k → D.host.E)) (hL : L.IsLattice D.host.E)
    (hU : Formalism.HermitianLatticesTheory.IsUnimodular (sesq D G) L) (sg : (D.host.E →+* ℂ) → ℕ × ℕ) :
    (hspOf D G herm nd L hL hU sg).gram = G := by sorry
