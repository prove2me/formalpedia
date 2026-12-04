-- Prove2me | Theorems.hex_ab.hex_2f.Thm_Formalism_L2_Col_col_ip_pos
-- name    : Formalism.L2.Col.col_ip_pos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T12:50:58.148706+00:00
-- url     : https://prove2.me/theorems/ab2fecdb-1923-5f11-b86a-e29d572b2806
-- title:
--   Col: col ip pos
-- statement:
--   The Col construction uses the col ip pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/NonDeg.lean#L426-L429
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/NonDeg.lean#L426-L429

import Mathlib
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_5d.hex_09.Def_Formalism_LocalToGlobal_Columns_RamifiedOperatorsNonvacuous
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
open ComplexOrder
variable {X : Fields}
variable {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)

theorem Formalism.L2.Col.col_ip_pos (hX : X.Ok) (u : Pr.Word) (j : ℕ) (σ : X.K →+* ℂ)
    (hσ : ∀ a : X.K, σ (star a) = starRingEnd ℂ (σ a)) {φ : ColV W Ch u j} (hφ : φ ≠ 0) :
    0 < σ ((colGSD W Ch u j).ip (colOk W Ch hX u j) φ φ) := by sorry
