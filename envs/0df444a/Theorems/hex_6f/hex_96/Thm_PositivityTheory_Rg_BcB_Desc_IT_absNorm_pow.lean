-- Prove2me | Theorems.hex_6f.hex_96.Thm_PositivityTheory_Rg_BcB_Desc_IT_absNorm_pow
-- name    : PositivityTheory.Rg.BcB.Desc.IT.absNorm_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:23:23.9342+00:00
-- url     : https://prove2.me/theorems/6f96fc7a-ad7d-5cb1-820f-c756d26c8dd3
-- title:
--   IT: abs Norm pow
-- statement:
--   The IT construction uses the abs Norm pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/LyingOverPrimes/InertThin.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/LyingOverPrimes/InertThin.lean#L39-L47

import Definitions.hex_7d.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RSplitCore2
import Definitions.hex_eb.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_LyingOverPrimes_InertThin
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem PositivityTheory.Rg.BcB.Desc.IT.absNorm_pow (P : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime) (hm : (p : 𝓞 K) ∈ P.asIdeal) :
    ∃ f, 1 ≤ f ∧ Ideal.absNorm P.asIdeal = p ^ f := by sorry
