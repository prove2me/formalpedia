-- Prove2me | Theorems.hex_81.hex_a3.Thm_GlobalTheory_RowEx_CarryTr_fockVectorNormalisation_of_space_eq_heq
-- name    : GlobalTheory.RowEx.CarryTr.fockVectorNormalisation_of_space_eq_heq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:49:41.631307+00:00
-- url     : https://prove2.me/theorems/81a3d478-7202-5094-93c7-0c2adefd6e2b
-- title:
--   Carry Tr: fock Vector Normalisation of space eq heq
-- statement:
--   The Carry Tr construction uses the fock Vector Normalisation of space eq heq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CarrySecond.lean#L151-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CarrySecond.lean#L151-L164

import Definitions.hex_21.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TwistPlacesOffPrimeQZero
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_61.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CarrySecond
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
noncomputable section
open GlobalTheory GlobalTheory.RowEx GlobalTheory.RowEx.CarryTr
open GlobalTheory.Mem

theorem GlobalTheory.RowEx.CarryTr.fockVectorNormalisation_of_space_eq_heq {D : D7} {ψ ψ' : AddChar (AF D.host.F) ℂ} (eψ : ψ' = ψ) {θ θ' : Formalism.IndefR.Datum.InfFam D} (eθ : θ' = θ)
    {S S' T T' : HSp D} (eS : S' = S) (eT : T' = T)
    {cS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {cS' : D.what₂.Tau → Matrix (Fin S'.rank) (Fin S'.rank) ℂ} (hcS : HEq cS' cS)
    {cT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ} {cT' : D.what₂.Tau → Matrix (Fin T'.rank) (Fin T'.rank) ℂ} (hcT : HEq cT' cT)
    {bS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ} {bS' : D.what₂.Tau → Matrix (Fin S'.rank) (Fin S'.rank) ℂ} (hbS : HEq bS' bS)
    {bT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ} {bT' : D.what₂.Tau → Matrix (Fin T'.rank) (Fin T'.rank) ℂ} (hbT : HEq bT' bT)
    {f : Formalism.IndefR.Datum.WO S T → ℂ} {f' : Formalism.IndefR.Datum.WO S' T' → ℂ} (hf : HEq f' f)
    {e : Formalism.MainNotions.TaylorLogMetric.VC D S.rank T.rank → ℂ} {e' : Formalism.MainNotions.TaylorLogMetric.VC D S'.rank T'.rank → ℂ} (he : HEq e' e)
    (c : ℂˣ) (o : ℂ →+* ℂ) (δ : ℂ)
    (h : ∀ k : FVar D T.rank S.rank →₀ ℕ, pureTensorO ψ θ S T cS cT bS bT f (MvPolynomial.monomial k 1) 0 =
      c * o ((k.prod fun v n => period δ v.1 ^ n) * Formalism.MainNotions.GL3Theta.applyAt0 D (MvPolynomial.monomial k 1) e)) :
    ∀ k : FVar D T'.rank S'.rank →₀ ℕ, pureTensorO ψ' θ' S' T' cS' cT' bS' bT' f' (MvPolynomial.monomial k 1) 0 =
      c * o ((k.prod fun v n => period δ v.1 ^ n) * Formalism.MainNotions.GL3Theta.applyAt0 D (MvPolynomial.monomial k 1) e') := by sorry
