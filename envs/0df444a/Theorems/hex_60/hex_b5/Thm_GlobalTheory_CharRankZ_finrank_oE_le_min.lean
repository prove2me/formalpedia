-- Prove2me | Theorems.hex_60.hex_b5.Thm_GlobalTheory_CharRankZ_finrank_oE_le_min
-- name    : GlobalTheory.CharRankZ.finrank_oE_le_min
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-11T06:08:25.893958+00:00
-- url     : https://prove2.me/theorems/60b54fd8-6bda-5db0-a444-22581d5019b8
-- title:
--   Char Rank Z: finrank o E le min
-- statement:
--   The Char Rank Z construction uses the finrank o E le min property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TorsionRankBound.lean#L80-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TorsionRankBound.lean#L80-L117

import Mathlib
import Definitions.hex_7c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLinForms
import Definitions.hex_f8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletion
import Definitions.hex_68.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionRankBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
noncomputable section
open GlobalTheory GlobalTheory.CharRankZ
open GlobalTheory.CharRank

theorem GlobalTheory.CharRankZ.finrank_oE_le_min {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
    {Xo : Moduli D l} {c : Coeff l} (Z : GMod Xo c) (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
    (ξ : Sp R ⟶ Z.X) (t : SAB H (Sp R)) (m : SABMap t Z.t ξ) (P : PELUnif (maximalIdeal R) t) (hCN : IsCN R)
    (hEt : IsEtaleCompletion (Scheme.stalkClosedPointTo ξ).hom) :
    Module.finrank (𝓞 E) P.D.toPre.X ≤ min D.p D.q := by sorry
