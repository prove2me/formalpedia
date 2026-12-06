-- Prove2me | Theorems.hex_4f.hex_91.Thm_GlobalTheory_TwFin_pi
-- name    : GlobalTheory.TwFin.pi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:44:11.628844+00:00
-- url     : https://prove2.me/theorems/4f91fceb-0a95-54c3-b04b-07ed77fbc68a
-- title:
--   Tw Fin: pi
-- statement:
--   The Tw Fin construction uses the pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerDecomposition.lean#L27-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerDecomposition.lean#L27-L39

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_b9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwFin
import Definitions.hex_c4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFinitenessGl1UnramifiedStatement
import Definitions.hex_07.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFinitenessSeparableNormStatement
import Definitions.hex_cd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerDecomposition
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.TwFin

theorem GlobalTheory.TwFin.pi {ι : Type} [Fintype ι] [DecidableEq ι] {H : ι → Type} [∀ i, Group (H i)] (θ : ∀ i, H i →* H i)
    (K : ∀ i, Subgroup (H i)) (δ N : ∀ i, H i) (h : ∀ i, TwFin (θ i) (K i) (δ i) (N i)) :
    TwFin (Pi.monoidHom fun i => (θ i).comp (Pi.evalMonoidHom H i)) (Subgroup.pi Set.univ K) δ N := by sorry
