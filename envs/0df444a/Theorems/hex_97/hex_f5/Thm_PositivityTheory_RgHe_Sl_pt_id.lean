-- Prove2me | Theorems.hex_97.hex_f5.Thm_PositivityTheory_RgHe_Sl_pt_id
-- name    : PositivityTheory.RgHe.Sl.pt_id
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:43:48.388899+00:00
-- url     : https://prove2.me/theorems/97f56195-1181-528f-b1bf-5f71b214cdde
-- title:
--   Sl: pt id
-- statement:
--   The Sl construction uses the pt id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/IntertwinerAdjoints/IntertwAdj.lean#L101-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/IntertwinerAdjoints/IntertwAdj.lean#L101-L118

import Definitions.hex_1a.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WeightOccurrence_OccSome
import Definitions.hex_7e.hex_29.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_OneLeDiff
import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_BranchingTraces_FormTSingle
import Definitions.hex_71.hex_66.Def_Development_WeilBound_CoreStatements_BranchingTraces_ExistsIntertwiner
import Definitions.hex_a0.hex_da.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_ColSq
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_f5.hex_09.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_IntertwinerAdjoints_IntertwAdj
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_df.hex_29.Thm_PositivityTheory_UnitaryDecomposition_X4_emb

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

theorem PositivityTheory.RgHe.Sl.pt_id {lam : Fin (n + 1) → ℝ} (hF : Fits ε ε' e) (hπ : IsDS ε lam π) (X : Dec ε lam π) (s : Fin (n + 1))
    (hs : s ∈ X.S) (η : H) (hη : η ∈ PI.PhMeasCore.smoothVecs (Jm ε) π) (h : UJ ε') :
    X.c s * ⟪X.pr s (Pi.single (zi e) η), X.πs s (emb e (um h)) (X.pr s (Pi.single (zi e) η))⟫_ℂ =
      ⟪η, π (emb e (um h)) (X.p s (Pi.single (zi e) η) (zi e))⟫_ℂ := by sorry
