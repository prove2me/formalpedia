-- Prove2me | Theorems.hex_5f.hex_de.Thm_P2M_GlobalTheory_exists_e8Form_value_coprime_oddPrimePow__b41639fec33b
-- name    : P2M_GlobalTheory_exists_e8Form_value_coprime_oddPrimePow__b41639fec33b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:57:28.185367+00:00
-- url     : https://prove2.me/theorems/5fde18b6-74a4-5fe2-a635-1e6c9907a737
-- title:
--   P2 M Global Theory exists e8 Form value coprime odd Prime Pow  b41639fec33b: P2 M Global Theory exists e8 Form value coprime odd Prime Pow  b41639fec33b
-- statement:
--   The P2 M Global Theory exists e8 Form value coprime odd Prime Pow  b41639fec33b construction uses the P2 M Global Theory exists e8 Form value coprime odd Prime Pow  b41639fec33b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsE8FormValueCoprimeOddPrimePow.lean#L49-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsE8FormValueCoprimeOddPrimePow.lean#L49-L64

import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotOrdGeOfNotMem
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_29.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsE8FormValueCoprimeOddPrimePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
open GlobalTheory
open Matrix

theorem P2M_GlobalTheory_exists_e8Form_value_coprime_oddPrimePow__b41639fec33b : ∀ (W : Matrix (Fin 8) (Fin 8) ℤ), IsE8 W → ∀ (p k : ℕ), p.Prime → p ≠ 2 →
    ∃ ε : Fin 8 → ℤ, Nat.Coprime ((p ^ k) ^ 2) (2 * (∑ u, ∑ v, W u v * ε u * ε v).natAbs) := by sorry

alias «GlobalTheory».«exists_e8Form_value_coprime_oddPrimePow'» := P2M_GlobalTheory_exists_e8Form_value_coprime_oddPrimePow__b41639fec33b
