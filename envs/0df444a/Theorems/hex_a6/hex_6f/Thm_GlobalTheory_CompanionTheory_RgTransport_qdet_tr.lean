-- Prove2me | Theorems.hex_a6.hex_6f.Thm_GlobalTheory_CompanionTheory_RgTransport_qdet_tr
-- name    : GlobalTheory.CompanionTheory.RgTransport.qdet_tr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:30:27.849498+00:00
-- url     : https://prove2.me/theorems/a66f52b8-1eaa-5a92-9a4b-c0c788db21a9
-- title:
--   Rg Transport: qdet tr
-- statement:
--   The Rg Transport construction uses the qdet tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetTransport.lean#L256-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetTransport.lean#L256-L258

import Mathlib
import Definitions.hex_61.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharSub
import Definitions.hex_f3.hex_5f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantAntiHomomorphismStatement
import Definitions.hex_87.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviSubspaceInvariantUnderBlocksStatement
import Definitions.hex_92.hex_9c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantBlockEigenvalueStatement
import Definitions.hex_b8.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TensorQuotientQuantumDeterminantEigenStatement
import Definitions.hex_1b.hex_4b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgTransport
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgTransport.qdet_tr (Y : GMod n) {m : ℕ} (ι : Fin m → Fin n) (hι : Function.Injective ι) (u : ℂ) :
    qdet (fun a b => (trMod Y).E (ι a) (ι b)) u = (qdet (fun a b => Y.E (ι a) (ι b)) u).dualMap := by sorry
