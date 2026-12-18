-- Prove2me | Theorems.hex_5b.hex_02.Thm_GlobalTheory_DetHT_Bridge_bLie_lieComb
-- name    : GlobalTheory.DetHT.Bridge.bLie_lieComb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T01:26:58.037006+00:00
-- url     : https://prove2.me/theorems/5b027226-994f-5926-8130-a33b72eabb6d
-- title:
--   Bridge: b Lie lie Comb
-- statement:
--   The Bridge construction uses the b Lie lie Comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConnectingStatement.lean#L162-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConnectingStatement.lean#L162-L167

import Mathlib
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackTangentCombination
import Definitions.hex_76.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToOverSurjective
import Definitions.hex_e0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTateWeil
import Definitions.hex_e7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfPowEqOne
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemLatHTIffNormTanEvLe
import Definitions.hex_a9.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectingStatement
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_d5.hex_a6.Thm_GlobalTheory_FlatModel_bLie_lieComb
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_12.hex_c7.Thm_GlobalTheory_LocM_FJ_DVF_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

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
open CategoryTheory Limits AlgebraicGeometry NumberField MonObj
open scoped NNReal TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.FlatModel GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM
open Formalism.MainNotions.DIV.Cons (intO)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DetHT GlobalTheory.DetHT.Bridge
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete

theorem GlobalTheory.DetHT.Bridge.bLie_lieComb {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime] [StarRing (𝓞 E)] (Q : PtP E p) :
    ∀ (m : ℕ) (a : Fin m → 𝓞_ℂ_[p]) (x : Fin m → LieG Q.Gt), Q.bLie (lieComb Q.Gt a x) = ∑ i, a i • Q.bLie (x i)
  := by sorry
