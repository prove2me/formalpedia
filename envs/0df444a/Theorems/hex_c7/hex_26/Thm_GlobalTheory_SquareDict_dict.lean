-- Prove2me | Theorems.hex_c7.hex_26.Thm_GlobalTheory_SquareDict_dict
-- name    : GlobalTheory.SquareDict.dict
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:55:20.280062+00:00
-- url     : https://prove2.me/theorems/c726d60b-5a4c-5961-b309-effa380f58e7
-- title:
--   Square Dict: dict
-- statement:
--   The Square Dict construction uses the dict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/Zact.lean#L21-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/Zact.lean#L21-L64

import Mathlib
import Definitions.hex_c7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsGridFr
import Definitions.hex_de.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStanding
import Definitions.hex_ca.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGridRouteKernelEqDetCharactersMulThetaKerneStatement
import Definitions.hex_1a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmallRouteKernelEqCharMulThetaKernelStatement
import Definitions.hex_dd.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RouteDatumMemAlgebraicVectorsGridFramesStatement
import Definitions.hex_ad.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmallRouteDatumMemAlgebraicVectorsGridFramesStatement
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSeesawHermitianTripleGridSquareOfStandingStatement
import Definitions.hex_40.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_Zact
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk
import Theorems.hex_61.hex_ea.Thm_GlobalTheory_FiltrationEquivalenceRelation_blk
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
open GlobalTheory.RouteSeesaw GlobalTheory.ChainFr
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.SquareDict

theorem GlobalTheory.SquareDict.dict : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {μ₀ : T}, L.Is μ₀ → ∀ (W : G.Weil) (t : T) (i j : Fin D.R.m)
    (A : Fr (G.V (.grid (↑i + 1) (↑j + 1)))) (A₁ : Fr (G.V (.grid ↑i ↑j))) (AV : Fr (G.V (.grid ↑i (↑j + 1)))) (AV₁ : Fr (G.V (.grid (↑i + 1) ↑j))),
    GlobalTheory.SquareDict.IsGridFr W _ A → GlobalTheory.SquareDict.IsGridFr W _ A₁ → GlobalTheory.SquareDict.IsGridFr W _ AV →
    GlobalTheory.SquareDict.IsGridFr W _ AV₁ →
    (SquareStanding G t → ∀ M : Vol G, M.Is t →
      GlobalTheory.SquareComm.IsTriple (G.V (.grid (↑i + 1) (↑j + 1))) (G.V (.grid ↑i ↑j)) (GlobalTheory.Doubling.hsum (G.V (.grid ↑i (↑j + 1))) (G.V (.grid (↑i + 1) ↑j))) (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.alpha G t i j) (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.beta G i j)) ∧
    ∀ (ωA : GlobalTheory.Grid.WRep (G.V (.grid (↑i + 1) (↑j + 1))) (GlobalTheory.Doubling.hsum (G.V (.grid ↑i (↑j + 1))) (G.V (.grid (↑i + 1) ↑j)))) (ωB : GlobalTheory.Grid.WRep (G.V (.grid ↑i ↑j)) (GlobalTheory.Doubling.hsum (G.V (.grid ↑i (↑j + 1))) (G.V (.grid (↑i + 1) ↑j)))),
    GlobalTheory.Grid.IsWeil W.ψ true _ _ (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.beta G i j) (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.beta G i j / GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.alpha G t i j) ωA →
    GlobalTheory.Grid.IsWeil W.ψ false _ _ (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.alpha G t i j) (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.alpha G t i j / GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.beta G i j) ωB →
    ∃ κ : GA D (G.V (.grid ↑i (↑j + 1))) × GA D (G.V (.grid (↑i + 1) ↑j)) → ℂ,
    ∀ (B : Frames G) (ρ : RealMatch W) (Θ : TotT G (routeBig t i j)) (Θ' : TotT G (routeSmall t i j)), IsMatched B t ρ i j Θ Θ' →
      GlobalTheory.SquareDict.datumA W Θ ∈ GlobalTheory.SquareComm.algF W.ψ W.θ true A (GlobalTheory.SquareComm.frSum AV AV₁) ∧
      GlobalTheory.SquareDict.datumB W Θ' ∈ GlobalTheory.SquareComm.algF W.ψ W.θ false A₁ (GlobalTheory.SquareComm.frSum AV AV₁) ∧
      (∀ g g₁ u, kerBig W Θ g g₁ u = κ (g, g₁) * thetaKO ωA u (GlobalTheory.SquareComm.blk _ _ (g, g₁)) (GlobalTheory.SquareDict.datumA W Θ)) ∧
      (∀ (z : GA D (G.V (.grid ↑i ↑j)) →₀ ℂ) g g₁ u, translates z (kerSmall W Θ' g g₁) u =
        κ (g, g₁) * thetaKO ωB u (GlobalTheory.SquareComm.blk _ _ (g, g₁)) (GlobalTheory.SquareDict.zact ωB z (GlobalTheory.SquareDict.datumB W Θ'))) ∧
      (∀ (M : Vol G) g g₁, ∫ u in M.fd _, kerBig W Θ g g₁ u ∂M.ν _ =
        κ (g, g₁) * GlobalTheory.SquareComm.thetaInt ωA (M.ν _) (M.fd _) (GlobalTheory.SquareDict.datumA W Θ) (GlobalTheory.SquareComm.blk _ _ (g, g₁))) ∧
      ∀ (M : Vol G) (z : GA D (G.V (.grid ↑i ↑j)) →₀ ℂ) g g₁, ∫ u in M.fd _, translates z (kerSmall W Θ' g g₁) u ∂M.ν _ =
        κ (g, g₁) * GlobalTheory.SquareComm.thetaInt ωB (M.ν _) (M.fd _) (GlobalTheory.SquareDict.zact ωB z (GlobalTheory.SquareDict.datumB W Θ'))
          (GlobalTheory.SquareComm.blk _ _ (g, g₁)) := by sorry
