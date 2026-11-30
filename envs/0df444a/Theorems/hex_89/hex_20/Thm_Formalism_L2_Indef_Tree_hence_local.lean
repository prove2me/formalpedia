-- Prove2me | Theorems.hex_89.hex_20.Thm_Formalism_L2_Indef_Tree_hence_local
-- name    : Formalism.L2.Indef.Tree.hence_local
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:24:22.895829+00:00
-- url     : https://prove2.me/theorems/89203e99-e3b8-4fb1-90ab-8d3313d5fff2
-- title:
--   Tree: hence local
-- statement:
--   The Tree construction uses the hence local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/FunctionalLowerBoundOfConditionsNumeric.lean#L564-L614
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/FunctionalLowerBoundOfConditionsNumeric.lean#L564-L614

import Definitions.hex_a4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefSide
import Definitions.hex_ae.hex_67.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_GridSquaresIndexEstimate
import Definitions.hex_70.hex_67.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocGlobIncl
import Definitions.hex_e9.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGlobalInclusion_SmulMemIdealSmul
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_d1.hex_fb.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_TwistFinrankEq
import Definitions.hex_e5.hex_cf.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PDescentCutA
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw lw meanLog matLat)
open Formalism.PairingDivisionLocalBalance (Pl wt HtLe meanInf)
open Formalism.HN (muMaxDef htMap)
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open PI.LocGlobInclWork

theorem Formalism.L2.Indef.Tree.hence_local {D nV dQ n : ℕ} (w : Pl K) (RR : Submodule (𝓞 K) (Fin D → K)) (ι : Matrix (Fin D) (Fin dQ) K)
    (Pq : Matrix (Fin dQ) (Fin nV) K) (Mt : Submodule (𝓞 K) (Fin nV → K)) (Ψ : Matrix (Fin n) (Fin D) K)
    (v : Matrix (Fin n) (Fin nV) K) (M : Submodule (𝓞 K) (Fin n → K)) (c : K) (hc : c ≠ 0) (δ : ℤ)
    (hRR : Formalism.HermitianLatticesTheory.localization₂ w.asIdeal RR = Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (matLat ι (matLat Pq Mt)))
    (heq : Ψ * ι * Pq = c⁻¹ • v)
    (hFP : Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (matLat v Mt) ≤ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (Formalism.HermitianLatticesTheory.idealSmul
        (((w.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ (-δ) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Submodule (𝓞 K) K) M)) :
    Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (RR.map ((Matrix.mulVecLin Ψ).restrictScalars (𝓞 K))) ≤
      Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (Formalism.HermitianLatticesTheory.idealSmul
        (((w.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ (-(vw w c + δ)) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Submodule (𝓞 K) K) M) := by sorry
