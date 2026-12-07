-- Prove2me | Theorems.hex_5a.hex_77.Thm_GlobalTheory_CompanionTheory_RgTransport_Raise_exists_capelliPoly_eq_sum
-- name    : GlobalTheory.CompanionTheory.RgTransport.Raise.exists_capelliPoly_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:20:07.185826+00:00
-- url     : https://prove2.me/theorems/5a777e62-dbfe-51b4-b398-860a3fd1b8ec
-- title:
--   Raise: exists capelli Poly eq sum
-- statement:
--   The Raise construction uses the exists capelli Poly eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/TensorQuotientQuantumDeterminantEigen.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/TensorQuotientQuantumDeterminantEigen.lean#L12-L23

import Mathlib
import Definitions.hex_61.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharSub
import Definitions.hex_f3.hex_5f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantAntiHomomorphismStatement
import Definitions.hex_1e.hex_d9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CommutingLocallyNilpotentCommonKernelStatement
import Definitions.hex_9f.hex_f6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TensorQuotientQuantumDeterminantEigen
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL GlobalTheory.CompanionTheory.RgTransport
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgTransport GlobalTheory.CompanionTheory.RgTransport.Raise

theorem GlobalTheory.CompanionTheory.RgTransport.Raise.exists_capelliPoly_eq_sum {m : ℕ} (χ : Fin m → ℂ) :
    ∃ a : ℕ → ℂ, ∀ Y : ℂ, Formalism.QuantumDeterminants.capP χ Y = ∑ j ∈ Finset.range (m + 1), Y ^ j * a j := by sorry
