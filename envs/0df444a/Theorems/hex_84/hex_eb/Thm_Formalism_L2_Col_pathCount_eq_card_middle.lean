-- Prove2me | Theorems.hex_84.hex_eb.Thm_Formalism_L2_Col_pathCount_eq_card_middle
-- name    : Formalism.L2.Col.pathCount_eq_card_middle
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:31:41.713162+00:00
-- url     : https://prove2.me/theorems/84eb8af9-686f-53e6-9536-8289920ddfe0
-- title:
--   Col: path Count eq card middle
-- statement:
--   The Col construction uses the path Count eq card middle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardPathsEqSubmodulePairs.lean#L279-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardPathsEqSubmodulePairs.lean#L279-L291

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
open Classical

theorem Formalism.L2.Col.pathCount_eq_card_middle (P Q : HeightOneSpectrum (𝓞 E)) (i j : ℕ) (d f : DecoSet E n ST SG) :
    decorationPathCount P.asIdeal Q.asIdeal i j d f =
      Nat.card {e : DecoSet E n ST SG // e ∈ d.heckeSet P.asIdeal i ∧ f ∈ e.heckeSet Q.asIdeal j} := by sorry
