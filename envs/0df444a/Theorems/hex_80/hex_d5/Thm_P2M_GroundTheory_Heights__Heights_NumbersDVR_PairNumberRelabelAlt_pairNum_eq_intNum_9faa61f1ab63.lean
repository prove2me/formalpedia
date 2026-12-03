-- Prove2me | Theorems.hex_80.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabelAlt_pairNum_eq_intNum_9faa61f1ab63
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabelAlt_pairNum_eq_intNum_9faa61f1ab63
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:54:21.76131+00:00
-- url     : https://prove2.me/theorems/80d55b39-33ce-5dc4-8577-4703ba10464c
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Pair Number Relabel Alt pair Num eq int Num 9faa61f1ab63: P2 M Ground Theory Heights  Heights Numbers DVR Pair Number Relabel Alt pair Num eq int Num 9f
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Pair Number Relabel Alt pair Num eq int Num 9faa61f1ab63 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Pair Number Relabel Alt pair Num eq int Num 9faa61f1ab63 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPairNumRelabel.lean#L54-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPairNumRelabel.lean#L54-L95

import Mathlib
import Definitions.hex_4f.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_JoinCoordCompMidSwapVars
import Definitions.hex_5c.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsVerticalComponentFibre
import Definitions.hex_f5.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberRelabel
import Definitions.hex_2c.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinVertDivIff
import Definitions.hex_00.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagClosurePullback
import Definitions.hex_aa.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinJoinPointNumbers
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_d3.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsFieldIntersectionExample
import Definitions.hex_41.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPairNumRelabel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IFamily IsFieldIntersection)
open GroundTheory.Heights₂.Heights.NumbersDVR.PairNumberRelabelAlt

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabelAlt_pairNum_eq_intNum_9faa61f1ab63 (hF : VerticalComponentFibre.Statement)
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
    (I : IFamily (IsLocalRing.ResidueField O) ι) (hI : IsFieldIntersection I)
    (P : Ideal (MRing ι O)) (d : ℕ) (hP : IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O P d)
    {r : ℕ} (y y' : Fin r → K → ℤ) (f g : Fin r → MRing ι O)
    (hv : ∀ l, IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsVertDiv O P (y l - y' l) (f l) (g l))
    (G : MvPolynomial (Fin r) ℤ) :
    IndefiniteRowSideFullHecke.NumbersDVR.Bundles.pairNum O I P d y y' f g G =
      IndefiniteRowSideFullHecke.NumbersDVR.Bundles.pairNum O (fun V _ L => intNum (IsLocalRing.ResidueField O) V L) P d
        y y' f g G := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«PairNumberRelabelAlt».«pairNum_eq_intNum» := P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabelAlt_pairNum_eq_intNum_9faa61f1ab63
