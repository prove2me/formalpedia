-- Prove2me | Theorems.hex_cf.hex_94.Thm_PositivityTheory_Rg_Rs_C3_Fl_exists_iwasawa_left
-- name    : PositivityTheory.Rg.Rs.C3.Fl.exists_iwasawa_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:51.77007+00:00
-- url     : https://prove2.me/theorems/cf94f36c-6733-53c9-a7ba-264869e2e83d
-- title:
--   Fl: exists iwasawa left
-- statement:
--   The Fl construction uses the exists iwasawa left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/IwasawaCompletion/ExistsIwasawaLeft.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/IwasawaCompletion/ExistsIwasawaLeft.lean#L37-L44

import Definitions.hex_0f.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_AwayPartMulIotaWPart
import Definitions.hex_43.hex_df.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_ExistsUpperUnitaryComplex
import Definitions.hex_2e.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_ExistsIwasawaLeft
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
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N c : ℕ} {n : Fin c → ℕ} (h : ∑ i, n i = N)

theorem PositivityTheory.Rg.Rs.C3.Fl.exists_iwasawa_left (g : GA E N) :
    ∃ u ∈ unipRad (Ad E) (stdBlocks n h), ∃ (m : ∀ i, GA E (n i)) (k : Kinf E N) (x : GL (Fin N) (Af E)),
      g = u * (leviEmb (Ad E) (stdBlocks n h) m * (infGL E N (Unitary.toUnits k) * finGL E N x)) := by sorry
