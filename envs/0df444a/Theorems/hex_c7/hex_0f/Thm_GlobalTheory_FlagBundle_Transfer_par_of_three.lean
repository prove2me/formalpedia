-- Prove2me | Theorems.hex_c7.hex_0f.Thm_GlobalTheory_FlagBundle_Transfer_par_of_three
-- name    : GlobalTheory.FlagBundle.Transfer.par_of_three
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:02:50.573413+00:00
-- url     : https://prove2.me/theorems/c70f556d-70a2-5863-96ff-00ec7bdd00cd
-- title:
--   Transfer: par of three
-- statement:
--   The Transfer construction uses the par of three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PointCarriesFrameFlagsTransferBetweenFlagBundles.lean#L27-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PointCarriesFrameFlagsTransferBetweenFlagBundles.lean#L27-L41

import Mathlib
import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoBear
import Definitions.hex_f9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointCarriesFrameFlagsTransferBetweenFlagBundles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle
open Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.Transfer
variable {ι : Type} {m : ι → ℕ}

theorem GlobalTheory.FlagBundle.Transfer.par_of_three {K : Type} [Field K] {k : ι → ℕ} {h h' P Q E L : Mat m K} (hP : ∀ τ, (P τ).det ≠ 0)
    (hQ : ∀ τ, (Q τ).det ≠ 0) (hE : ∀ τ, (E τ).det ≠ 0) (hL : Par k ⊤ L) (G1 : Par k ⊤ (h * P⁻¹))
    (G2 : Par k ⊤ (h' * (L * (P * E))⁻¹)) (G3 : Par k ⊤ (h' * (Q * E)⁻¹)) : Par k ⊤ (h * Q⁻¹) := by sorry
