-- Prove2me | Theorems.hex_a1.hex_df.Thm_GlobalTheory_HeckeSup_phi_mem_liftSub
-- name    : GlobalTheory.HeckeSup.phi_mem_liftSub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:48:53.5328+00:00
-- url     : https://prove2.me/theorems/a1df31c6-df42-500f-9303-7a0d91447525
-- title:
--   Hecke Sup: phi mem lift Sub
-- statement:
--   The Hecke Sup construction uses the phi mem lift Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ShiftSubTranslate.lean#L142-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ShiftSubTranslate.lean#L142-L153

import Mathlib
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_b2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointIntertwines
import Definitions.hex_66.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultValueLeftContLevel
import Definitions.hex_69.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ShiftSubTranslate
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
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeSup
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.FWT Formalism.L2.Pj Formalism.IndefR.Lev ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {C : Formalism.L2.Pj.Core D} [Algebra C.Q.c.F D.what₂.LL] {R : RealDat D A C.Q.c.F} {i : Fin D.R.m}
  (O : OMDat C R i Unit (fun _ => A.μ0)) {κ : WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : (R.MW i (sg0 D A)).Vec}
  {ι : (C.Q.Dw ((i : ℕ) + 1)).La →ₗ[𝓞 D.host.E] (Fin (Wc D i).rank → D.host.E)}
  {x₀ : (D.host.E →+* ℂ) → Matrix (Fin D.R.r) (Fin D.R.r) ℂ}
  {cE c0 : (C.U ((i : ℕ) + 1) O.s0).Comp → ℂ}

theorem GlobalTheory.HeckeSup.phi_mem_liftSub (h0 : ∀ k, c0 k ≠ 0) (hE : O.EquivAt κ cE) (hE0 : O.EquivAt κ c0) {f : C.R ((i : ℕ) + 1)}
    (hf : f ∈ C.cuspA ((i : ℕ) + 1) (wtA κ) κ.n) : O.phi c0 f ∈ liftSub (LiftW R i) (ratio O cE c0) := by sorry
