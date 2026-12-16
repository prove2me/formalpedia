-- Prove2me | Theorems.hex_a0.hex_c9.Thm_GlobalTheory_ShFam_Pad_natCast_mem_nonunits_of_induces
-- name    : GlobalTheory.ShFam.Pad.natCast_mem_nonunits_of_induces
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:44:58.020379+00:00
-- url     : https://prove2.me/theorems/a0c9f0e3-4c67-5047-bd67-cb6dd22242f8
-- title:
--   Pad: nat Cast mem nonunits of induces
-- statement:
--   The Pad construction uses the nat Cast mem nonunits of induces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NatCastMemNonunitsOfInduces.lean#L12-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NatCastMemNonunitsOfInduces.lean#L12-L30

import Mathlib
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_90.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCastMemNonunitsOfInduces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad

theorem GlobalTheory.ShFam.Pad.natCast_mem_nonunits_of_induces (D : D7) (p : ℕ) [hp : Fact p.Prime] (la : PlL D p) (W : ValuationSubring ℂ)
    (h : ∀ x : D.what₂.LL, D.what₂.embLL x ∈ W ↔ la.1.valuation D.what₂.LL x ≤ 1) : (p : ℂ) ∈ W.nonunits := by sorry
