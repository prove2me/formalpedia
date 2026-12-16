-- Prove2me | Theorems.hex_73.hex_b9.Thm_GlobalTheory_BigRoute_modGrowth_integral_norm_kerBig
-- name    : GlobalTheory.BigRoute.modGrowth_integral_norm_kerBig
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T11:35:35.3552+00:00
-- url     : https://prove2.me/theorems/73b9df5e-8b96-5e05-8be3-ebc158f11174
-- title:
--   Big Route: mod Growth integral norm ker Big
-- statement:
--   The Big Route construction uses the mod Growth integral norm ker Big property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModerateGrowthIntegralNormKernelBigVertexRoute.lean#L17-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModerateGrowthIntegralNormKernelBigVertexRoute.lean#L17-L58

import Mathlib
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTriple
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_d7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAdelicHeightOrthogonalSumEmbeddingLeMulStatement
import Definitions.hex_a5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigRouteKernelNormLeConstMulThetaKernelStatement
import Definitions.hex_41.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareThetaTripleExistsSignatureRankSumLtStatement
import Definitions.hex_af.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModerateGrowthIntegralNormKernelBigVertexRoute
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.BigRoute

theorem GlobalTheory.BigRoute.modGrowth_integral_norm_kerBig {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} (hWC : GlobalTheory.SquareSt.WeilConvergence) {μ₀ : T} (hL : L.Is μ₀)
    (W : G.Weil) (B : Frames G) (ρ : RealMatch W) (t : T) (i j : Fin D.R.m) (hT : SquareTriple W t i j)
    (M : Vol G) (hM : M.Is t) (Θ : TotT G (routeBig t i j)) (Θ' : TotT G (routeSmall t i j)) (hΘ : IsMatched B t ρ i j Θ Θ') (g₁ : GA D (G.V (.grid (i + 1) j))) :
    GlobalTheory.Grow.ModGrowth (G.V (.grid i (j + 1))) (fun g => ∫ u in M.fd (.grid (i + 1) (j + 1)), ‖kerBig W Θ g g₁ u‖ ∂M.ν (.grid (i + 1) (j + 1))) := by sorry
