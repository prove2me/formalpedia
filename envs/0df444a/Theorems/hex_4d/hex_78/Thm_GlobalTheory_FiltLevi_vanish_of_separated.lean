-- Prove2me | Theorems.hex_4d.hex_78.Thm_GlobalTheory_FiltLevi_vanish_of_separated
-- name    : GlobalTheory.FiltLevi.vanish_of_separated
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:34:21.23484+00:00
-- url     : https://prove2.me/theorems/4d7890e2-2c40-5a99-aaf0-f84cee873859
-- title:
--   Filt Levi: vanish of separated
-- statement:
--   The Filt Levi construction uses the vanish of separated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationCentralCharDistinct.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationCentralCharDistinct.lean#L17-L29

import Mathlib
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_35.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationCentralCharDistinct
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FiltLevi
variable {G V Y : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
  {ρ : Representation ℂ G V} {τ : Representation ℂ G Y}

theorem GlobalTheory.FiltLevi.vanish_of_separated (S T : Subrepresentation ρ) {z : G} {c c' : ℂ} (hcc : c ≠ c')
    (hτ : ∀ y, τ z y = c • y) (hS : ∀ y, subQuot S T z y = c' • y) (f : V →ₗ[ℂ] Y)
    (hf : ∀ v, f (ρ z v) = τ z (f v)) (h0 : ∀ v ∈ T.toSubmodule, f v = 0) :
    ∀ v ∈ S.toSubmodule, f v = 0 := by sorry
