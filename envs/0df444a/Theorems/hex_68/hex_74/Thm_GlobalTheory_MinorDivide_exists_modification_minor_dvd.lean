-- Prove2me | Theorems.hex_68.hex_74.Thm_GlobalTheory_MinorDivide_exists_modification_minor_dvd
-- name    : GlobalTheory.MinorDivide.exists_modification_minor_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:33:07.091181+00:00
-- url     : https://prove2.me/theorems/68747f3e-df21-5c4c-9558-b3e961fe732f
-- title:
--   Minor Divide: exists modification minor dvd
-- statement:
--   The Minor Divide construction uses the exists modification minor dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalFramesFamily.lean#L62-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalFramesFamily.lean#L62-L99

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_3c.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFrameOfForallExists
import Definitions.hex_e4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelNonvanishingWeights
import Definitions.hex_1b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalFramesFamily
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MinorDivide
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.VB GlobalTheory.CechPic
open GlobalTheory.TrueGeo.SmallSec (fnMap)

theorem GlobalTheory.MinorDivide.exists_modification_minor_dvd : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (B : GlobalTheory.Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ (n : ℕ) (r m : Fin n → ℕ) (E F : Fin n → B.X.Modules) (u : ∀ i, F i ⟶ E i), (∀ (i : Fin n) (x : B.X), ∃ (V : B.X.Opens) (eF : Fin (m i) → Γ(F i, V)) (eE : Fin (r i) → Γ(E i, V)) (a : Matrix (Fin (r i)) (Fin (m i)) Γ(B.X, V)), x ∈ V ∧ IsAffineOpen V ∧ GlobalTheory.VB.IsFrame eF ∧ GlobalTheory.VB.IsFrame eE ∧ (∀ j, (u i).app V (eF j) = ∑ k, a k j • eE k) ∧ ∃ J : Fin (r i) → Fin (m i), (a.submatrix id J).det ≠ 0) → ∃ (B' : GlobalTheory.Vert.Model O) (f : GlobalTheory.Vert.Model.Hom B' B), GlobalTheory.IsNormalScheme B'.X ∧ f.relDim = 0 ∧ ∀ (i : Fin n) (y : B'.X), ∃ (V : B'.X.Opens) (eF : Fin (m i) → Γ((Scheme.Modules.pullback f.f).obj (F i), V)) (eE : Fin (r i) → Γ((Scheme.Modules.pullback f.f).obj (E i), V)) (a : Matrix (Fin (r i)) (Fin (m i)) Γ(B'.X, V)) (J : Fin (r i) → Fin (m i)), y ∈ V ∧ GlobalTheory.VB.IsFrame eF ∧ GlobalTheory.VB.IsFrame eE ∧ (∀ j, ((Scheme.Modules.pullback f.f).map (u i)).app V (eF j) = ∑ k, a k j • eE k) ∧ (a.submatrix id J).det ≠ 0 ∧ ∀ K : Fin (r i) → Fin (m i), (a.submatrix id J).det ∣ (a.submatrix id K).det := by sorry
