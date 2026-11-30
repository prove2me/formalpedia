-- Prove2me | Theorems.hex_61.hex_ab.Thm_PositivityTheory_Xgf_isogeny_decomposition_product_basis_of_lieBasis
-- name    : PositivityTheory.Xgf.isogeny_decomposition_product.basis_of_lieBasis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:50:16.544284+00:00
-- url     : https://prove2.me/theorems/61ab6e68-9fba-5fec-93fa-30e6897a6295
-- title:
--   isogeny decomposition product: basis of lie Basis
-- statement:
--   The isogeny decomposition product construction uses the basis of lie Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GLieIntB.lean#L29-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GLieIntB.lean#L29-L61

import Definitions.hex_20.hex_6a.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GLieIntA
import Definitions.hex_22.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinearStatement
import Definitions.hex_db.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelIsBaseChangeStatement
import Definitions.hex_1a.hex_2a.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GLieIntB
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
open GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.isogeny_decomposition_product
variable {R : Type} [CommRing R]

theorem PositivityTheory.Xgf.isogeny_decomposition_product.basis_of_lieBasis {A : Over (Sp R)} [GrpObj A] (v : epsR R ⟶ A) (hv : IsLieBasis ![v]) {E : Type}
    [AddCommGroup E] [Module R E] (M : LieModel A (𝟙 (Sp R)) E) :
    ∃ b : Module.Basis (Fin 1) R E, (M.pt (b 0)).left = v.left := by sorry
