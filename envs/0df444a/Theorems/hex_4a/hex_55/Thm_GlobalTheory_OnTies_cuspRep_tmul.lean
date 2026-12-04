-- Prove2me | Theorems.hex_4a.hex_55.Thm_GlobalTheory_OnTies_cuspRep_tmul
-- name    : GlobalTheory.OnTies.cuspRep_tmul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:47:28.961486+00:00
-- url     : https://prove2.me/theorems/4a555539-0a65-5d02-a71d-3dc5f581ee81
-- title:
--   On Ties: cusp Rep tmul
-- statement:
--   The On Ties construction uses the cusp Rep tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TiedRecordExistsOfActionPin.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TiedRecordExistsOfActionPin.lean#L63-L67

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_d3.hex_42.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRepIsLevAct
import Definitions.hex_b0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TiedRecordExistsOfActionPin
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
open GlobalTheory GlobalTheory.OnTies
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.FormTies
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable (B : WeightFamilies.Prov D) {j : ℕ} {w : WeightFamilies.Wt D j} {K : Type} [Field K] [NumberField K] [Algebra B.KO K] {n : ℕ}
omit [NumberField K]

theorem GlobalTheory.OnTies.cuspRep_tmul (z : (Fin n → K) ≃ₗ[K] K ⊗[B.KO] B.Cusp j w) {P : Type} [Group P]
    (ρ : Representation B.KO P (B.Cusp j w)) (g : P) (F : B.Cusp j w) :
    cuspRep B z ρ g (z.symm (1 ⊗ₜ F)) = z.symm (1 ⊗ₜ ρ g F) := by sorry
