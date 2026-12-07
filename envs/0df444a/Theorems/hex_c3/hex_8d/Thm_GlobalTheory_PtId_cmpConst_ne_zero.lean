-- Prove2me | Theorems.hex_c3.hex_8d.Thm_GlobalTheory_PtId_cmpConst_ne_zero
-- name    : GlobalTheory.PtId.cmpConst_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:22:55.112475+00:00
-- url     : https://prove2.me/theorems/c38d1b15-5cc3-51b0-82e0-e0f8bb8593b5
-- title:
--   Pt Id: cmp Const ne zero
-- statement:
--   The Pt Id construction uses the cmp Const ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelMapExtension.lean#L158-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelMapExtension.lean#L158-L163

import Mathlib
import Definitions.hex_9f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHomogeneousOfRowDeg
import Definitions.hex_fb.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesFourthStatement
import Definitions.hex_e2.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionDeterminantRootStatement
import Definitions.hex_49.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesThirdStatement
import Definitions.hex_32.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignThirdStatement
import Definitions.hex_4e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesFirstStatement
import Definitions.hex_01.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelOfLinearMapStatement
import Definitions.hex_be.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDataPinnedFormsStatement
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_ed.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelMapExtension
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
noncomputable section
open GlobalTheory GlobalTheory.PtId
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {F : Face D A}
  {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
  {i : Fin D.R.m} {Tp : Type} {tup : Tp → T0}

theorem GlobalTheory.PtId.cmpConst_ne_zero {ka : ℂ} (hka : ka ≠ 0) (δ : ℤˣ) (d : ℕ) : cmpConst D ka δ d ≠ 0 := by sorry
