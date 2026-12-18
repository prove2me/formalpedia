-- Prove2me | Theorems.hex_66.hex_e8.Thm_GlobalTheory_PairTerm_arMix_dCh
-- name    : GlobalTheory.PairTerm.arMix_dCh
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T07:15:11.862908+00:00
-- url     : https://prove2.me/theorems/66e892b7-f19c-5802-8729-a1fd837f17ed
-- title:
--   Pair Term: ar Mix d Ch
-- statement:
--   The Pair Term construction uses the ar Mix d Ch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TerminalChainOfHyp.lean#L154-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TerminalChainOfHyp.lean#L154-L179

import Mathlib
import Definitions.hex_96.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasChainW
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_12.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VdivLnIdFalse
import Definitions.hex_ac.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairStatementOfHeightAlterationStatement
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialNumeratorLinearExtension
import Definitions.hex_d0.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TerminalChainOfHyp
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_PrincipalIntegral_sym
import Theorems.hex_b3.hex_5d.Thm_GlobalTheory_Published_ArCalc_arMix
import Theorems.hex_4e.hex_5e.Thm_GlobalTheory_Published_CycleHeights_arMix
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PairTerm
variable {L A Cp ι : Type} [Fintype Cp] [Fintype ι]
variable {Tau : Type} [Fintype Tau] {N g : ℕ}

theorem GlobalTheory.PairTerm.arMix_dCh (I : ArIn Tau N g Cp) (Sx : Finset ℕ) (R : ℝ) (q : ℕ) (sym : ∀ c, Bool × L → I.A c)
    (rt : Rt Tau N → L) (wl : Fin g ⊕ Fin g → L)
    (h₁ : ∀ c b x, sym c (b, rt x) = I.root (Function.update (ArIn.ind Sx) q b) R x c)
    (h₂ : ∀ c b l, sym c (b, wl l) = I.whole (Function.update (ArIn.ind Sx) q b) R l c) (k : ℕ)
    (G : MvPolynomial (Vm Tau N) ℚ) :
    I.arMix Sx R q (dCh Tau N k * toR G) = ∑ c, numL (I.num c) (dimFl Tau N + 1)
      (rename (sym c) (toR (evL rt wl ((X (Sum.inr (false, k)) - X (Sum.inr (true, k))) * G)))) := by sorry
