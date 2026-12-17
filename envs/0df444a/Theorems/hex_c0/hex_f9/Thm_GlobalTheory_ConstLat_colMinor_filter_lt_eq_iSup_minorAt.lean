-- Prove2me | Theorems.hex_c0.hex_f9.Thm_GlobalTheory_ConstLat_colMinor_filter_lt_eq_iSup_minorAt
-- name    : GlobalTheory.ConstLat.colMinor_filter_lt_eq_iSup_minorAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:03:14.123868+00:00
-- url     : https://prove2.me/theorems/c0f96a17-1252-5ab7-a229-1a210fdf7bec
-- title:
--   Const Lat: col Minor filter lt eq i Sup minor At
-- statement:
--   The Const Lat construction uses the col Minor filter lt eq i Sup minor At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColMinorEqSupMinors.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColMinorEqSupMinors.lean#L11-L22

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_fa.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FnEquivApply
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColMinorEqSupMinors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat GlobalTheory.WholeFlag.Glue GlobalTheory.ConstLat.CramerFrame
open scoped Classical
open GlobalTheory GlobalTheory.ConstLat

theorem GlobalTheory.ConstLat.colMinor_filter_lt_eq_iSup_minorAt : ∀ {K : Type} [Field K] (w : AbsoluteValue K ℝ) {n g : ℕ} (M : Matrix (Fin n) (Fin g) K) (k : ℕ) (hk : k ≤ g), colMinor w M (Finset.univ.filter fun l : Fin g => (l : ℕ) < k) = ⨆ τ : Fin k → Fin n, w (minorAt M k hk τ) := by sorry
