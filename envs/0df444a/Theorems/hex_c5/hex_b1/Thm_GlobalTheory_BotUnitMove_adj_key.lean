-- Prove2me | Theorems.hex_c5.hex_b1.Thm_GlobalTheory_BotUnitMove_adj_key
-- name    : GlobalTheory.BotUnitMove.adj_key
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:55:57.135373+00:00
-- url     : https://prove2.me/theorems/c5b12376-5bec-5b71-9ad3-0c2a0f45a234
-- title:
--   Bot Unit Move: adj key
-- statement:
--   The Bot Unit Move construction uses the adj key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSupportedUnitariesMovingBottomTriples.lean#L191-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSupportedUnitariesMovingBottomTriples.lean#L191-L201

import Mathlib
import Definitions.hex_07.hex_76.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemHalfCosetSelf
import Definitions.hex_32.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdLatEq
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_20.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIdempotentPlaceChartFiniteAdeles
import Definitions.hex_86.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalisationEqStdAtOfCongruentOneAtPrime
import Definitions.hex_a4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteAdeleCMMemIntegralOfIdempotent
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_34.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaLiftIdempotentFormStatement
import Definitions.hex_89.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFinitePartIdempotentBlendMemLatticeStabilStatement
import Definitions.hex_c5.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportedUnitariesMovingBottomTriples
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.BotUnitMove
variable {D : D7}

theorem GlobalTheory.BotUnitMove.adj_key {R S : Type} [CommRing R] [CommRing S] (c : R →+* R) (f : R →+* S) {a w : ℕ}
    (G' Gi' : Matrix (Fin a) (Fin a) R) (H Hi : Matrix (Fin w) (Fin w) R) (u : Matrix (Fin w) (Fin a) R)
    (βa₀ βa₁ : GL (Fin a) S) (βw₀ βw₁ : GL (Fin w) S)
    (hG : (Gi'.map c).transpose = G') (hH : (H.map c).transpose = Hi)
    (h4 : (HMul.hMul G' (u.map c).transpose).map f = HMul.hMul (βa₁ * βa₀⁻¹).val ((u.map c).transpose.map f))
    (h5 : (HMul.hMul (HMul.hMul G' (u.map c).transpose) Hi).map f =
      HMul.hMul ((HMul.hMul G' (u.map c).transpose).map f) (βw₀ * βw₁⁻¹).val) :
    HMul.hMul (HMul.hMul (βa₁⁻¹).val (((HMul.hMul (HMul.hMul H u) Gi').map c).transpose.map f)) βw₁.val =
      HMul.hMul (HMul.hMul (βa₀⁻¹).val ((u.map c).transpose.map f)) βw₀.val := by sorry
