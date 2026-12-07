-- Prove2me | Theorems.hex_c1.hex_7c.Thm_GlobalTheory_TrueGeo_HtModel_ht_eq
-- name    : GlobalTheory.TrueGeo.HtModel.ht_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:56:58.224349+00:00
-- url     : https://prove2.me/theorems/c17c7075-d333-5c7b-bf4a-8004083c9145
-- title:
--   Ht Model: ht eq
-- statement:
--   The Ht Model construction uses the ht eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RatValEqValAt.lean#L42-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RatValEqValAt.lean#L42-L138

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_6a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalEquationsHeightSumStatement
import Definitions.hex_8b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEmbeddingsCardStatement
import Definitions.hex_e4.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointAlgebraicStatement
import Definitions.hex_be.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericPointsEquivFibreStatement
import Definitions.hex_24.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSectionExtensionStatement
import Definitions.hex_28.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatValEqValAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.HtModel
open Classical

theorem GlobalTheory.TrueGeo.HtModel.ht_eq : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (A : Adl C Y) (M : TrueGeo.Model Y) (L : HermLB M.p) (k : ℕ+), A.Induced M L k 0 → ∀ (x : Y.X) (a : ℝ), IsClosed ({x} : Set Y.X) → ArInt.IsPtHt L (M.j x) a → A.ht x = a / (((k : ℕ) : ℝ) * (A.n : ℕ)) := by sorry
