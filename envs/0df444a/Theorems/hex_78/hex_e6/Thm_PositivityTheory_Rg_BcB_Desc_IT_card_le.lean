-- Prove2me | Theorems.hex_78.hex_e6.Thm_PositivityTheory_Rg_BcB_Desc_IT_card_le
-- name    : PositivityTheory.Rg.BcB.Desc.IT.card_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:23:06.006486+00:00
-- url     : https://prove2.me/theorems/78e6a44c-826a-5181-aca9-cff02ce0e113
-- title:
--   IT: card le
-- statement:
--   The IT construction uses the card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/LyingOverPrimes/InertThin.lean#L50-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/LyingOverPrimes/InertThin.lean#L50-L78

import Definitions.hex_7d.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RSplitCore2
import Definitions.hex_eb.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_LyingOverPrimes_InertThin
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.Desc PositivityTheory.Rg.BcB.Desc.IT
variable {K : Type} [Field K] [NumberField K]
open scoped Classical

theorem PositivityTheory.Rg.BcB.Desc.IT.card_le {p : ℕ} (hp : p.Prime) (s : Finset (HeightOneSpectrum (𝓞 K))) :
    (s.filter fun P => (p : 𝓞 K) ∈ P.asIdeal).card ≤ Module.finrank ℚ K := by sorry
