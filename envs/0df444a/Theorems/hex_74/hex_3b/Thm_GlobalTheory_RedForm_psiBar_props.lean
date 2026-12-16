-- Prove2me | Theorems.hex_74.hex_3b.Thm_GlobalTheory_RedForm_psiBar_props
-- name    : GlobalTheory.RedForm.psiBar_props
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:56:21.452902+00:00
-- url     : https://prove2.me/theorems/743b8434-7f78-5d9f-b79e-c06d0067aeb2
-- title:
--   Red Form: psi Bar props
-- statement:
--   The Red Form construction uses the psi Bar props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BaseChangeAdjoint.lean#L61-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BaseChangeAdjoint.lean#L61-L78

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsExtendResidue
import Definitions.hex_0c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open scoped TensorProduct
open GlobalTheory.EigenSplit GlobalTheory.HTLat GlobalTheory.TotalFrame
open GlobalTheory GlobalTheory.RedForm

theorem GlobalTheory.RedForm.psiBar_props : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (p : ℕ) (ct : At S κ p),
  (∀ a : 𝓞 D.host.E, (A.H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) ((A.H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) a) = a) ∧
  (∀ (a : 𝓞 D.host.E) (x y : ct.LaBar), ct.psiBar x ((baseChangeAction ct.kbar (Module.toModuleEnd ℤ S.Dw.La : 𝓞 D.host.E →+* Module.End ℤ S.Dw.La)) a y) = ct.psiBar ((baseChangeAction ct.kbar (Module.toModuleEnd ℤ S.Dw.La : 𝓞 D.host.E →+* Module.End ℤ S.Dw.La)) ((A.H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) a) x) y) ∧
  (∀ x : ct.LaBar, (∀ y, ct.psiBar x y = 0) → x = 0) := by sorry
