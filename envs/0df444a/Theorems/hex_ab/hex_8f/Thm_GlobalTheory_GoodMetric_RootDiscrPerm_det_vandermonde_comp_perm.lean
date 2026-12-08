-- Prove2me | Theorems.hex_ab.hex_8f.Thm_GlobalTheory_GoodMetric_RootDiscrPerm_det_vandermonde_comp_perm
-- name    : GlobalTheory.GoodMetric.RootDiscrPerm.det_vandermonde_comp_perm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T17:41:56.988124+00:00
-- url     : https://prove2.me/theorems/ab8f00ce-98ee-5c3e-9856-24dd2d5f53e4
-- title:
--   Root Discr Perm: det vandermonde comp perm
-- statement:
--   The Root Discr Perm construction uses the det vandermonde comp perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagRelativeTangentTopChernRenameBlockPerm.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagRelativeTangentTopChernRenameBlockPerm.lean#L12-L16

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

theorem GlobalTheory.GoodMetric.RootDiscrPerm.det_vandermonde_comp_perm {R : Type*} [CommRing R] {N : ℕ} (v : Fin N → R) (σ : Equiv.Perm (Fin N)) :
    (Matrix.vandermonde (fun i => v (σ i))).det = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * (Matrix.vandermonde v).det := by sorry
