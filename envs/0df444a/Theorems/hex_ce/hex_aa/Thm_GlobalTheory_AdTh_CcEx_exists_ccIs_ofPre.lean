-- Prove2me | Theorems.hex_ce.hex_aa.Thm_GlobalTheory_AdTh_CcEx_exists_ccIs_ofPre
-- name    : GlobalTheory.AdTh.CcEx.exists_ccIs_ofPre
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T00:29:12.13265+00:00
-- url     : https://prove2.me/theorems/ceaa1d19-e1bf-5574-b98b-98dae8410228
-- title:
--   Cc Ex: exists cc Is of Pre
-- statement:
--   The Cc Ex construction uses the exists cc Is of Pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCuspIsThClsDOfPre.lean#L28-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCuspIsThClsDOfPre.lean#L28-L50

import Mathlib
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JEvExists
import Definitions.hex_b8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefMapNormEquivariantBasisOfPre
import Definitions.hex_69.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesFirst
import Definitions.hex_94.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesSecond
import Definitions.hex_f0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesSixth
import Definitions.hex_df.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapRowOfSerOf
import Definitions.hex_a9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelOfLinearMap
import Definitions.hex_fe.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDataPinnedForms
import Definitions.hex_ed.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelMapExtension
import Definitions.hex_df.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCuspIsThClsDOfPre
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.CcEx
noncomputable section
open GlobalTheory.ClsVal.Cmp

theorem GlobalTheory.AdTh.CcEx.exists_ccIs_ofPre : Formalism.MainNotions.ModuliIntegralCharts.H1.ChartIndepSt2 → ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T0 D.R.m) (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec), GlobalTheory.RealGeo.PreChar R → TieIn T R κ v₀ → ∀ (i : Fin D.R.m) (Tp : Type) (tup : Tp → T0) (O : OMDat T.toCore R i Tp tup), O.Pins (κ i) (v₀ i (sg0 D A)) (iotaW T i) (T.x₀ ((i : ℕ) + 1) O.s0) → ∃ cc, CcIs R.θ (Vc D i) (Wc D i) (rank_Wc i) (T.U ((i : ℕ) + 1) O.s0) O.dict O.mu (T.x₀ ((i : ℕ) + 1) O.s0) (R.ωP i A.μ0) (R.vacP i) cc := by sorry
