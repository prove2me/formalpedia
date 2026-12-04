-- Prove2me | Theorems.hex_c6.hex_80.Thm_PositivityTheory_RgHe_Sl_corner_val
-- name    : PositivityTheory.RgHe.Sl.corner_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:06:31.331465+00:00
-- url     : https://prove2.me/theorems/c680f6b4-218c-504c-be9f-a93a942826a8
-- title:
--   Sl: corner val
-- statement:
--   The Sl construction uses the corner val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/IntertwinerAdjoints/IntertwAdj.lean#L24-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/IntertwinerAdjoints/IntertwAdj.lean#L24-L84

import Definitions.hex_1a.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WeightOccurrence_OccSome
import Definitions.hex_7e.hex_29.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_OneLeDiff
import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_BranchingTraces_FormTSingle
import Definitions.hex_71.hex_66.Def_Development_WeilBound_CoreStatements_BranchingTraces_ExistsIntertwiner
import Definitions.hex_a0.hex_da.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_ColSq
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_f5.hex_09.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_IntertwinerAdjoints_IntertwAdj
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.Sl
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition PI.DSInfCharCap CompanionTheory.D.DSIC Formalism.FourierDecayAlt.P.CapelliAbstractCharacter PositivityTheory.UnitaryDecomposition.Com
variable {n : ℕ} {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool} {e : Fin n ⊕ Unit ≃ Fin (n + 1)}
  {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  {π : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → (H →L[ℂ] H)} {σ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')}

theorem PositivityTheory.RgHe.Sl.corner_val {lam : Fin (n + 1) → ℝ} {mu : Fin n → ℝ} (hF : Fits ε ε' e) (hl : Formalism.QuantumDeterminants.IsHCParam lam)
    (hm : Formalism.QuantumDeterminants.IsHCParam mu) (hπ : IsDS ε lam π) (hσ : IsDS ε' mu σ) (X : Dec ε lam π) (s : Fin (n + 1))
    (hs : s ∈ X.S) (hκ : X.κ s = (lam s : ℂ) + (((n + 1 : ℕ) : ℂ) - 1) / 2) (P : H →L[ℂ] H') (hP : Intertw ε' e π σ P)
    (η : H) (hη : η ∈ PI.PhMeasCore.smoothVecs (Jm ε) π) :
    (∏ j ∈ univ.erase s, ((lam j - lam s : ℝ) : ℂ)) • P (X.p s (Pi.single (zi e) η) (zi e)) =
      (∏ j, ((mu j - lam s + 1 / 2 : ℝ) : ℂ)) • P η := by sorry
