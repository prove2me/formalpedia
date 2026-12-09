-- Prove2me | Theorems.hex_b8.hex_dc.Thm_GlobalTheory_T_weylAntisymmetrization_rename_swap_neg
-- name    : GlobalTheory.T.weylAntisymmetrization_rename_swap_neg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T00:43:39.013641+00:00
-- url     : https://prove2.me/theorems/b8dcf1bd-6d0f-5307-80bf-6d57f18fe485
-- title:
--   T: weyl Antisymmetrization rename swap neg
-- statement:
--   The T construction uses the weyl Antisymmetrization rename swap neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeylAntisymmetrizationRenameSwapNegStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeylAntisymmetrizationRenameSwapNegStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylAntisymmetrizationRenameSwapNeg
import Mathlib
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Definitions.hex_ad.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylAntisymmetrizationRenameSwapNegStatement
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weylAntisymmetrization_rename_swap_neg : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : ι → ℕ) (Q : MvPolynomial (Root m) ℝ) (τ : ι) (i j : Fin (m τ)), i ≠ j → rename (Equiv.swap (⟨τ, i⟩ : Root m) ⟨τ, j⟩) (antisymm Q) = -antisymm Q := by sorry
