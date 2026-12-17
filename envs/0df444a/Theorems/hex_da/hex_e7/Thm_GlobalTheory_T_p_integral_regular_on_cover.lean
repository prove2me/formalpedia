-- Prove2me | Theorems.hex_da.hex_e7.Thm_GlobalTheory_T_p_integral_regular_on_cover
-- name    : GlobalTheory.T.p_integral_regular_on_cover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:22:59.26522+00:00
-- url     : https://prove2.me/theorems/dae7c484-20b3-5c0c-a8ea-ae395c14918f
-- title:
--   T: p integral regular on cover
-- statement:
--   The T construction uses the p integral regular on cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PIntegralRegularOnCoverStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PIntegralRegularOnCoverStatement.lean#L9-L10

import Mathlib
import Definitions.hex_8e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PIntegralRegularOnCover
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_aa.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PIntegralRegularOnCoverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.p_integral_regular_on_cover : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (p : ℕ), p.Prime → ∀ (f : V.X.functionField), PInt p f → ∀ x : V.X, Ov p x → RegAt x f := by sorry
