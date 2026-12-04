-- Prove2me | Theorems.hex_74.hex_31.Thm_Formalism_L2_SG_BlockScaling_rset_of_stV
-- name    : Formalism.L2.SG.BlockScaling.rset_of_stV
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:34:04.970636+00:00
-- url     : https://prove2.me/theorems/7431173d-4e21-555a-9d82-1b4e349ec068
-- title:
--   Block Scaling: rset of st V
-- statement:
--   The Block Scaling construction uses the rset of st V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BlockScaling.lean#L116-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BlockScaling.lean#L116-L171

import Definitions.hex_d6.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeOrbVecFin
import Definitions.hex_1d.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ModelMeasure
import Definitions.hex_f9.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_StandardCoordinates
import Definitions.hex_93.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PiMeasureScaling
import Definitions.hex_79.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TriangularProducts
import Definitions.hex_be.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_QuotientSpan
import Definitions.hex_7b.hex_52.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealConjugatorData
import Definitions.hex_50.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RootPatterns
import Definitions.hex_79.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BlockScaling
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.BlockScaling
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf

theorem Formalism.L2.SG.BlockScaling.rset_of_stV {D : D7} {X : HidaSetting D} (v : InfinitePlace X.B.I.F) {lam : ℂ} (hl : lam ≠ 0)
    {Q : Matrix (Fin X.B.I.n) (Fin (2 * D.R.rS + D.R.k + 1)) ℂ} {Qi : Matrix (Fin (2 * D.R.rS + D.R.k + 1)) (Fin X.B.I.n) ℂ}
    (hT : IsTranspC X v lam D.R.k D.R.rS Q Qi) (u u' : D.what₂.Word) (γ : X.B.I.Ginf) (hh hh' : Formalism.REAL.UJ (X.B.I.ε v))
    (he : ∀ a, Formalism.MainNotions.S.uMat hh *ᵥ rv X.B.I v (X.eR a) = rv X.B.I v (X.eR a))
    (hz : Formalism.MainNotions.S.uMat hh *ᵥ rv X.B.I v (X.zR u) = rv X.B.I v (X.zR u))
    (he' : ∀ a, Formalism.MainNotions.S.uMat hh' *ᵥ rv X.B.I v (X.eR a) = rv X.B.I v (X.eR a))
    (hz' : Formalism.MainNotions.S.uMat hh' *ᵥ rv X.B.I v (X.zR u') = rv X.B.I v (X.zR u'))
    (hzW : Formalism.QuantumDeterminants.inWb D.R.k D.R.rS (Qi *ᵥ rv X.B.I v (X.zR u)))
    (hzW' : Formalism.QuantumDeterminants.inWb D.R.k D.R.rS (Qi *ᵥ rv X.B.I v (X.zR u')))
    (y : Formalism.REAL.UJ (X.B.I.ε v)) (hy : y ∈ Formalism.L2.SG.NGPin.StV X u u' γ v) :
    Formalism.L2.SG.RealObj.trG Q Qi (hh⁻¹ * y * hh) ∈
      Formalism.FourierDecayAlt.C6.Rset (Formalism.L2.SG.RealObj.trG Q Qi (hh⁻¹ * γ v * hh')) := by sorry
