-- Prove2me | Theorems.hex_a5.hex_bc.Thm_GlobalTheory_SplitChart_chart
-- name    : GlobalTheory.SplitChart.chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:44:53.123493+00:00
-- url     : https://prove2.me/theorems/a5bcc22e-af79-5783-9048-bb5e7fdfdb0d
-- title:
--   Split Chart: chart
-- statement:
--   The Split Chart construction uses the chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitaryGroupIsoGL.lean#L54-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitaryGroupIsoGL.lean#L54-L84

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_f8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerLocallyCompact
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_f7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajorantStabilizerIwasawaLine
import Definitions.hex_15.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerCommutesMajorant
import Definitions.hex_c5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryGroupIsoGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
open Formalism.UG (IsUnifV qV)
noncomputable section
open GlobalTheory GlobalTheory.SplitChart
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}

theorem GlobalTheory.SplitChart.chart : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (n : ℕ) (Y : Spc F E n), IsCMExt F E σ → IsHermND σ Y.J → Y.L.IsLattice E →
    ∀ v : Pl F, IsSelfDualAt σ Y.Jᵀ Y.L v → ∀ K : Subgroup (UA σ Y.J), IsStab B K →
    ∀ (t : E →ₐ[F] Fv F v) (b : GL (Fin n) (Fv F v)), IsSplitBasis t Y.L b →
    ∃ e : UAtSub σ Y (evFin F v) ≃ₜ* GL (Fin n) (Fv F v), (∀ g, e g = GlobalTheory.KSplit.locMat t b g.1) ∧
      ∀ g, g.1 ∈ K ↔ e g ∈ KGL v n := by sorry
