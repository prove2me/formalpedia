-- Prove2me | Theorems.hex_7a.hex_8a.Thm_GlobalTheory_SiegLoc_eq_of_associated_pow_irreducible
-- name    : GlobalTheory.SiegLoc.eq_of_associated_pow_irreducible
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:48:00.474398+00:00
-- url     : https://prove2.me/theorems/7a8af861-22bc-5399-af74-281469b9b891
-- title:
--   Sieg Loc: eq of associated pow irreducible
-- statement:
--   The Sieg Loc construction uses the eq of associated pow irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InConeOfCoordinateSquares.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InConeOfCoordinateSquares.lean#L10-L13

import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_8a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InConeOfCoordinateSquares
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc GlobalTheory
open GlobalTheory GlobalTheory.SiegLoc

theorem GlobalTheory.SiegLoc.eq_of_associated_pow_irreducible {W : Type} [CommRing W] [IsDomain W] {ϖ : W} (hϖ : Irreducible ϖ) {a b : ℕ}
    (h : Associated (ϖ ^ a) (ϖ ^ b)) : a = b := by sorry
