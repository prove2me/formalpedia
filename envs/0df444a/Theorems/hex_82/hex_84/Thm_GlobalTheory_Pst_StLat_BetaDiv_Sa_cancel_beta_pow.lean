-- Prove2me | Theorems.hex_82.hex_84.Thm_GlobalTheory_Pst_StLat_BetaDiv_Sa_cancel_beta_pow
-- name    : GlobalTheory.Pst.StLat.BetaDiv.Sa_cancel_beta_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:34:22.612791+00:00
-- url     : https://prove2.me/theorems/82846885-b497-5f03-945d-c1e466aef62d
-- title:
--   Beta Div: Sa cancel beta pow
-- statement:
--   The Beta Div construction uses the Sa cancel beta pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AinfAdjoinBetaImageDivBetaPow.lean#L68-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AinfAdjoinBetaImageDivBetaPow.lean#L68-L75

import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_b4.hex_09.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_NonemptyAlgebra
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_41.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AinfAdjoinBetaImageDivBetaPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.StLat GlobalTheory.Pst.StLat.BetaDiv
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Pst.StLat.BetaDiv.Sa_cancel_beta_pow (ϖ : Per.Fl l) (hϖ : ϖ.untilt = ((l : ℕ) : Per.OC l))
    (hk : Per.kerP l = Ideal.span {beta ϖ}) (i : ℕ) : ∀ c : Per.AinfP l, beta ϖ ^ i * c ∈ Sa ϖ → c ∈ Sa ϖ := by sorry
