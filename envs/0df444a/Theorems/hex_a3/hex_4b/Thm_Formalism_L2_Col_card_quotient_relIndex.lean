-- Prove2me | Theorems.hex_a3.hex_4b.Thm_Formalism_L2_Col_card_quotient_relIndex
-- name    : Formalism.L2.Col.card_quotient_relIndex
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:32:17.707298+00:00
-- url     : https://prove2.me/theorems/a34b6837-e841-518e-9010-c7e2ed124d86
-- title:
--   Col: card quotient rel Index
-- statement:
--   The Col construction uses the card quotient rel Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardPathsEqSubmodulePairs.lean#L329-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardPathsEqSubmodulePairs.lean#L329-L345

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_b7.hex_6e.Def_Formalism_LocalToGlobal_Columns_CardPathsEqSubmodulePairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.card_quotient_relIndex {C B N : Submodule (𝓞 E) (Sp E n)} (hCB : C ≤ B) :
    Nat.card ((N ⧸ C.comap N.subtype) ⧸ (B.comap N.subtype).map (C.comap N.subtype).mkQ) =
      B.toAddSubgroup.relIndex N.toAddSubgroup ∧
    Nat.card ((B.comap N.subtype).map (C.comap N.subtype).mkQ) * B.toAddSubgroup.relIndex N.toAddSubgroup =
      C.toAddSubgroup.relIndex N.toAddSubgroup := by sorry
