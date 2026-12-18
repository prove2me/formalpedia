-- Prove2me | Theorems.hex_9a.hex_90.Thm_GlobalTheory_T_drAt_spMap_eq_drVia
-- name    : GlobalTheory.T.drAt_spMap_eq_drVia
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T23:26:58.469895+00:00
-- url     : https://prove2.me/theorems/9a90d6ed-0876-5045-b044-b3d4e9b0bd42
-- title:
--   T: dr At sp Map eq dr Via
-- statement:
--   The T construction uses the dr At sp Map eq dr Via property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DrAtSpMapEqDrViaStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DrAtSpMapEqDrViaStatement.lean#L12-L13

import Mathlib
import Definitions.hex_2a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrAtSpMapEqDrVia
import Mathlib
import Definitions.hex_39.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrViaNonneg
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_6f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrAtSpMapEqDrViaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.drAt_spMap_eq_drVia : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (k : s.Comp) (la : AllWt.Weight S.Dw) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (φ : K →+* ℂ_[p]) (y : Sp K ⟶ (Φ.C k).Y.X) (f : (Φ.C k).Y.Fn), drAt Φ k la p (spMap φ ≫ y) f = drVia Φ k la p y φ f := by sorry
