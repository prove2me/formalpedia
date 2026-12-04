-- Prove2me | Theorems.hex_d2.hex_da.Thm_PositivityTheory_Rg_Rs_C3_Fl_commute_iota
-- name    : PositivityTheory.Rg.Rs.C3.Fl.commute_iota
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:08.591303+00:00
-- url     : https://prove2.me/theorems/d2dab53a-064d-5e93-ad57-4955e2d76713
-- title:
--   Fl: commute iota
-- statement:
--   The Fl construction uses the commute iota property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/IwasawaCompletion/AwayPartMulIotaWPart.lean#L91-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/IwasawaCompletion/AwayPartMulIotaWPart.lean#L91-L98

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
variable {E : Type} [Field E] [NumberField E]
variable {N : ℕ} {w : HeightOneSpectrum (𝓞 E)}

theorem PositivityTheory.Rg.Rs.C3.Fl.commute_iota [IsTotallyComplex E] {y : GA E N} (hy : wPart N w y = 1) (x : GL (Fin N) (w.adicCompletion E)) :
    y * iota N w x = iota N w x * y := by sorry
