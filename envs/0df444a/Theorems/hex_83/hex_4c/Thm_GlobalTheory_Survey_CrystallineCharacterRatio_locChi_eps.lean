-- Prove2me | Theorems.hex_83.hex_4c.Thm_GlobalTheory_Survey_CrystallineCharacterRatio_locChi_eps
-- name    : GlobalTheory.Survey.CrystallineCharacterRatio.locChi_eps
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:17:40.265648+00:00
-- url     : https://prove2.me/theorems/834c26a1-cb86-5926-b4b7-4f8f0cd3d878
-- title:
--   Crystalline Character Ratio: loc Chi eps
-- statement:
--   The Crystalline Character Ratio construction uses the loc Chi eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/NonGaloisSurvey/CrystallineCharacterRatio.lean#L79-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/NonGaloisSurvey/CrystallineCharacterRatio.lean#L79-L97

import Mathlib
import Definitions.hex_a1.hex_b9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockCharactersCrystalline
import Definitions.hex_e1.hex_09.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_CrystallineCyclotomic
import Definitions.hex_79.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_CrystallineCharacterRatio
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.CrystallineCharacterRatio
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Module TensorProduct
  GlobalTheory.IndefiniteRowSideFullHecke.BlockCharactersCrystallineNonGaloisCusps
variable (D : D7) (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E))
  (hw : w ∈ placesOver D.host.E (D.nd.l i))

theorem GlobalTheory.Survey.CrystallineCharacterRatio.locChi_eps (g : Br.G D.nbr i w hw) :
    ((Br.locChi D.nbr i w hw (epsU D.nd i) g : (Br.LL D.nbr i w hw)ˣ) : Br.LL D.nbr i w hw) =
      algebraMap ℚ_[D.nd.l i] (Br.LL D.nbr i w hw)
        (((Br.PD D.loc D.nbr i w hw).χ g : ℚ_[D.nd.l i]ˣ) : ℚ_[D.nd.l i]) := by sorry
