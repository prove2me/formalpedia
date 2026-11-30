-- Prove2me | Theorems.hex_58.hex_e5.Thm_PositivityTheory_Xgf_isogeny_decomposition_product_bc_eps
-- name    : PositivityTheory.Xgf.isogeny_decomposition_product.bc_eps
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:07:51.201279+00:00
-- url     : https://prove2.me/theorems/58e5e412-9864-5f8e-a4b3-fef47363e6a0
-- title:
--   isogeny decomposition product: bc eps
-- statement:
--   The isogeny decomposition product construction uses the bc eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GLieInt.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GLieInt.lean#L36-L40

import Definitions.hex_8f.hex_68.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GLieIntC
import Definitions.hex_f2.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalenceStatement
import Definitions.hex_52.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFreeOfSmoothStatement
import Definitions.hex_70.hex_61.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualFamilyIsBasisStatement
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelEigenvectorsActionStatement
import Definitions.hex_78.hex_88.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GLieInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.isogeny_decomposition_product

theorem PositivityTheory.Xgf.isogeny_decomposition_product.bc_eps {R V : Type} [CommRing R] [CommRing V] (f : R →+* V) (N : ℕ) :
    spMap (dualMap f) ≫ spMap (GlobalTheory.CompanionTheory.Ar.epsMul (N : R)) = spMap (GlobalTheory.CompanionTheory.Ar.epsMul (N : V)) ≫ spMap (dualMap f) := by sorry
