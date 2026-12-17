-- Prove2me | Theorems.hex_d6.hex_d8.Thm_PositivityTheory_Rg_Rs_satakeAscent_sum_rev
-- name    : PositivityTheory.Rg.Rs.satakeAscent.sum_rev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:35:27.932299+00:00
-- url     : https://prove2.me/theorems/d6d88497-5146-55a0-8d7a-d44e85a3f066
-- title:
--   satake Ascent: sum rev
-- statement:
--   The satake Ascent construction uses the sum rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSatAsc.lean#L68-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSatAsc.lean#L68-L73

import Definitions.hex_3d.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatCore
import Definitions.hex_f0.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatTw
import Definitions.hex_50.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_EventuallySatV
import Definitions.hex_33.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasSatGLLocRep
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_0c.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatAsc
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.satakeAscent
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
omit [IsTotallyComplex E]

theorem PositivityTheory.Rg.Rs.satakeAscent.sum_rev {d : ℕ} (w : HeightOneSpectrum (𝓞 E)) (B₀ : Multiset ℂˣ) :
    ∑ i : Fin d, satTw w (-(spehExp d i : ℂ)) B₀ = ∑ i : Fin d, satTw w (spehExp d i : ℂ) B₀ := by sorry
