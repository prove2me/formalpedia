-- Prove2me | Theorems.hex_db.hex_33.Thm_GlobalTheory_doubleSum_eq_dotProduct_mapMatrix_mulVec
-- name    : GlobalTheory.doubleSum_eq_dotProduct_mapMatrix_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:55:31.382154+00:00
-- url     : https://prove2.me/theorems/db335246-226a-5d55-b16e-cc27e2381148
-- title:
--   Global Theory: double Sum eq dot Product map Matrix mul Vec
-- statement:
--   The Global Theory construction uses the double Sum eq dot Product map Matrix mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselLinkKappaAdjointTauFactor.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselLinkKappaAdjointTauFactor.lean#L10-L13

import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_6e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLinkKappaAdjointTauFactor
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory

theorem GlobalTheory.doubleSum_eq_dotProduct_mapMatrix_mulVec {R K : Type*} [CommRing R] {m n : ℕ} (g : R → R) (f : K → R)
    (s : Fin m → R) (G : Matrix (Fin m) (Fin n) K) (v : Fin n → R) :
    (∑ i, ∑ j, g (s i) * f (G i j) * v j) = (fun i => g (s i)) ⬝ᵥ (G.map f *ᵥ v) := by sorry
