-- Prove2me | Theorems.hex_73.hex_37.Thm_GlobalTheory_GoodMetric_RootDiscrPerm_rootDiscr_eq_prod_det
-- name    : GlobalTheory.GoodMetric.RootDiscrPerm.rootDiscr_eq_prod_det
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T17:43:37.341687+00:00
-- url     : https://prove2.me/theorems/73377b5a-bd8d-59ef-a59a-43aaa159a9f5
-- title:
--   Root Discr Perm: root Discr eq prod det
-- statement:
--   The Root Discr Perm construction uses the root Discr eq prod det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagRelativeTangentTopChernRenameBlockPerm.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagRelativeTangentTopChernRenameBlockPerm.lean#L18-L21

import Mathlib
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Definitions.hex_9a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRelativeTangentTopChernRenameBlockPerm
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.RootDiscrPerm

theorem GlobalTheory.GoodMetric.RootDiscrPerm.rootDiscr_eq_prod_det (ι : Type) [Fintype ι] (m : ι → ℕ) :
    rootDiscr m = ∏ τ, (Matrix.vandermonde (fun i : Fin (m τ) => (X ⟨τ, i⟩ : MvPolynomial (Root m) ℝ))).det := by sorry
