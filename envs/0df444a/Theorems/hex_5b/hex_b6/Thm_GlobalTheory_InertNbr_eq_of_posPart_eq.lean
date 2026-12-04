-- Prove2me | Theorems.hex_5b.hex_b6.Thm_GlobalTheory_InertNbr_eq_of_posPart_eq
-- name    : GlobalTheory.InertNbr.eq_of_posPart_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:27:09.146625+00:00
-- url     : https://prove2.me/theorems/5bb67afa-c779-53bc-ab36-c62a5c7e5a4e
-- title:
--   Inert Nbr: eq of pos Part eq
-- statement:
--   The Inert Nbr construction uses the eq of pos Part eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemIdSZpowIff.lean#L265-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemIdSZpowIff.lean#L265-L289

import Mathlib
import Definitions.hex_43.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneSubMemIdS
import Definitions.hex_8d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InTypeIsoSortedPos
import Definitions.hex_b9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSZpowIff
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg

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

theorem GlobalTheory.InertNbr.eq_of_posPart_eq {d d' : List ℤ} (h : d.Pairwise fun a b => b ≤ a) (h' : d'.Pairwise fun a b => b ≤ a)
    (hl : d.length = d'.length) (s : (d.map Neg.neg).reverse = d) (s' : (d'.map Neg.neg).reverse = d')
    (e : posPart d = posPart d') : d = d' := by sorry
