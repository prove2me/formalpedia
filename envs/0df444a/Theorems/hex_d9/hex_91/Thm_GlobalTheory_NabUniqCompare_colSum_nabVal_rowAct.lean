-- Prove2me | Theorems.hex_d9.hex_91.Thm_GlobalTheory_NabUniqCompare_colSum_nabVal_rowAct
-- name    : GlobalTheory.NabUniqCompare.colSum_nabVal_rowAct
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:52:26.996971+00:00
-- url     : https://prove2.me/theorems/d991be37-4943-4cb3-9131-ae27bba5b2f5
-- title:
--   Nab Uniq Compare: col Sum nab Val row Act
-- statement:
--   The Nab Uniq Compare construction uses the col Sum nab Val row Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/XLaterHarmonicNotMemSpan.lean#L180-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/XLaterHarmonicNotMemSpan.lean#L180-L229

import Mathlib
import Definitions.hex_52.hex_9d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndSt
import Definitions.hex_d0.hex_68.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_HarmonicChartValues
import Definitions.hex_36.hex_e2.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_TotalDegreeEqOfMemHarmA
import Definitions.hex_be.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNatCastSmulCoeffIsIntegral
import Definitions.hex_49.hex_64.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicSumTriangularFrameChange
import Definitions.hex_ad.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InvariantOperatorValueTriangularChange
import Definitions.hex_9b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsTriangularReframeExistsAndUnique
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EqZeroOfFischSelf
import Definitions.hex_b1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_XLaterHarmonicNotMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NabUniqCompare
open AlgebraicGeometry CategoryTheory NumberField
open Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.HarmonicSystemChartValues
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
open GlobalTheory.RowSpan GlobalTheory.RowTriangular ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open scoped TensorProduct

theorem GlobalTheory.NabUniqCompare.colSum_nabVal_rowAct [StarRing (𝓞 E)] {S : Type} [CommRing S] [Algebra c.F S] [Algebra ℚ S] {d : ℕ}
    (B : Germ.FB S d (𝓞 E)) (hg : Germ.PS S 2 d) (k : ℕ) {n : ℕ} (f : Fin n → MvPowerSeries (Fin 1 × Fin d) S)
    (u u' : Lt1 Dw → Fin d → S) (g : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) c.F)
    (hu : ∀ τ i e, u' ⟨τ, i⟩ e = ∑ j, algebraMap c.F S (g τ i j) * u ⟨τ, j⟩ e)
    (P : MvPolynomial (LtN Dw n) c.F) :
    colSum c (fun b α => B.nabVal S hg H.w0 k (f b) u' (MvPolynomial.monomial α 1)) P =
      colSum c (fun b α => B.nabVal S hg H.w0 k (f b) u (MvPolynomial.monomial α 1)) (rowAct g P) := by sorry
