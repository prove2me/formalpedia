-- Prove2me | Theorems.hex_81.hex_34.Thm_PositivityTheory_Rg_Rs_C3_Fl_cornerGL_mem_unipRad
-- name    : PositivityTheory.Rg.Rs.C3.Fl.cornerGL_mem_unipRad
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:41:57.018842+00:00
-- url     : https://prove2.me/theorems/8134735b-797b-5952-a8a2-da9a0672d342
-- title:
--   Fl: corner GL mem unip Rad
-- statement:
--   The Fl construction uses the corner GL mem unip Rad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/IwasawaCompletion/AwayPartMulIotaWPart.lean#L44-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/IwasawaCompletion/AwayPartMulIotaWPart.lean#L44-L52

import Definitions.hex_67.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_FlDefs
import Definitions.hex_0f.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_AwayPartMulIotaWPart
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.SmGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.C3 PositivityTheory.Rg.Rs.C3.Fl
variable {R S : Type} [CommRing R] [CommRing S] {c N : ℕ} {n : Fin c → ℕ}

theorem PositivityTheory.Rg.Rs.C3.Fl.cornerGL_mem_unipRad (e : (Σ a, Fin (n a)) ≃ Fin N) (s : R →ₙ+* S) {u : GL (Fin N) R}
    (hu : u ∈ unipRad R e) : cornerGL N s u ∈ unipRad S e := by sorry
