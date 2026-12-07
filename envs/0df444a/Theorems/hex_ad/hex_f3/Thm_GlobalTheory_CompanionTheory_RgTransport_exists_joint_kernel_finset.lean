-- Prove2me | Theorems.hex_ad.hex_f3.Thm_GlobalTheory_CompanionTheory_RgTransport_exists_joint_kernel_finset
-- name    : GlobalTheory.CompanionTheory.RgTransport.exists_joint_kernel_finset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:15:00.049529+00:00
-- url     : https://prove2.me/theorems/adf3e9da-a2d4-5013-9708-4ede900fbd67
-- title:
--   Rg Transport: exists joint kernel finset
-- statement:
--   The Rg Transport construction uses the exists joint kernel finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CommutingLocallyNilpotentCommonKernel.lean#L8-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CommutingLocallyNilpotentCommonKernel.lean#L8-L44

import Mathlib
import Definitions.hex_61.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharSub
import Definitions.hex_7d.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CommutingLocallyNilpotentCommonKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL GlobalTheory.CompanionTheory.RgTransport
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgTransport

theorem GlobalTheory.CompanionTheory.RgTransport.exists_joint_kernel_finset {V : Type} [AddCommGroup V] [Module ℂ V]
    (I : Submodule ℂ V) (hI : I ≠ ⊥) (D : ℂ → Module.End ℂ V)
    (hcomm : ∀ Y Y', Commute (D Y) (D Y'))
    (hstab : ∀ Y, ∀ x ∈ I, D Y x ∈ I)
    (hnil : ∀ Y, ∀ x ∈ I, ∃ N : ℕ, (D Y ^ N) x = 0) (F : Finset ℂ) :
    ∃ w ∈ I, w ≠ 0 ∧ ∀ Y ∈ F, D Y w = 0 := by sorry
