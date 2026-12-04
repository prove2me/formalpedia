-- Prove2me | Theorems.hex_7c.hex_f2.Thm_GlobalTheory_InertNbr_posPart_pairwise
-- name    : GlobalTheory.InertNbr.posPart_pairwise
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:24:49.77449+00:00
-- url     : https://prove2.me/theorems/7cf2047e-f586-54d2-9dbd-fa33a1b6823c
-- title:
--   Inert Nbr: pos Part pairwise
-- statement:
--   The Inert Nbr construction uses the pos Part pairwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemIdSZpowIff.lean#L248-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemIdSZpowIff.lean#L248-L251

import Mathlib
import Definitions.hex_43.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneSubMemIdS
import Definitions.hex_8d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InTypeIsoSortedPos
import Definitions.hex_b9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSZpowIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Col GlobalTheory.InertNbr
open Formalism.L2.DIV (Pl kP St resS oToS idS cmpS)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.InertNbr
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.InertNbr.posPart_pairwise {d : List ℤ} (h : d.Pairwise fun a b => b ≤ a) : (posPart d).Pairwise (· ≥ ·) := by sorry
