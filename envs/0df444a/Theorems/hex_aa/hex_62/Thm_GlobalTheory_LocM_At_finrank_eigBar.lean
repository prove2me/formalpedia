-- Prove2me | Theorems.hex_aa.hex_62.Thm_GlobalTheory_LocM_At_finrank_eigBar
-- name    : GlobalTheory.LocM.At.finrank_eigBar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:50:39.161758+00:00
-- url     : https://prove2.me/theorems/aa62c9e1-6af6-5731-95a4-3c77a9b33230
-- title:
--   At: finrank eig Bar
-- statement:
--   The At construction uses the finrank eig Bar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankSpanImageOfIsCompl.lean#L49-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankSpanImageOfIsCompl.lean#L49-L87

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsExtendResidue
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_0c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DetCondTensorDefinite
import Definitions.hex_fc.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankSpanImageOfIsCompl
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
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
  ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open GlobalTheory.EigenSplit GlobalTheory.HTLat GlobalTheory.TotalFrame GlobalTheory.FlagPts
open scoped TensorProduct
open GlobalTheory.EigenSplit

theorem GlobalTheory.LocM.At.finrank_eigBar : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (p : ℕ) (ct : At S κ p),
    ∀ τ : PsiT D, Module.finrank ct.kbar (ct.eigBar τ) = N := by sorry
