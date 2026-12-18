-- Prove2me | Theorems.hex_69.hex_1b.Thm_UpperTheory_exists_geo_of_signature_rank_bounds
-- name    : UpperTheory.exists_geo_of_signature_rank_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:07:01.089401+00:00
-- url     : https://prove2.me/theorems/691bca62-d365-5be6-b340-4fbf5c300fc4
-- title:
--   Upper Theory: exists geo of signature rank bounds
-- statement:
--   The Upper Theory construction uses the exists geo of signature rank bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsGeoOfSignatureRankBounds.lean#L115-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsGeoOfSignatureRankBounds.lean#L115-L178

import Mathlib
import Definitions.hex_b7.hex_bd.Def_Development_AutomorphicArithmetic_LocalEmbeddings_StageGeoDefs
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_7c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TripleFrameBaseExists
import Definitions.hex_68.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGoodRationalSchroedingerModelStatement
import Definitions.hex_98.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateUnitaryAdelicIsoMapHaarFundamentalDomaiStatement
import Definitions.hex_80.hex_73.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsSplitBasisConjLatticeOfSelfDualFrame
import Definitions.hex_54.hex_01.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsSplitBasisSkewLatticeOfFrame
import Definitions.hex_20.hex_96.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsGeoOfSignatureRankBounds
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints GlobalTheory.Grid GlobalTheory.ChainFr GlobalTheory.SquareComm GlobalTheory.FinMatch
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Geo piW chrW unifAt latAtV At SInf)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.TripleRead (thO ptO)
open GlobalTheory.AdelicU (evFin splitPrime IsSplitBasis)
open GlobalTheory.BotMatch (evW)
open GlobalTheory.StageGeo
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.exists_geo_of_signature_rank_bounds :
    ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (T : Type) (A A' WW : HSp D) (X : Tri T A A' WW) (FA : Fr A) (FA' : Fr A') (FW : Fr WW)
        (hr : A.rank + A'.rank = WW.rank) (Bs : Base D.host.F D.host.E) (p q : ℕ), Bs.IsGood D.sp.cm.sig → Bs.ψ = ψ →
        (∀ w, ∃ τ, ∀ x, (Bs.emb w).1 x = starRingEnd ℂ (tauE D τ x)) → X.rA.Is → X.rA'.Is → X.rW.Is →
        IsHaarFD A X.m X.fd → IsHaarFD A' X.m' X.fd' →
        GlobalTheory.ConstRatio.NegIdx A p → GlobalTheory.ConstRatio.NegIdx A' q → GlobalTheory.ConstRatio.NegIdx WW (p + q) →
        Even (A.rank + A'.rank) → A'.rank + 2 * (2 * (p + q) + 1) < A.rank → 2 * (p + q) + 1 < A'.rank →
        (∀ w, ((A.rank + A'.rank : ℕ) : ℤ) < Bs.mα w - Bs.mβ w) →
        ∃ Γ : Geo D.sp.cm.sig A.rank A'.rank, Γ.p = p ∧ Γ.q = q ∧ Γ.IsGood Bs ∧ IsStageGeo ψ X FA FA' FW hr Bs Γ := by sorry
