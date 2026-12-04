-- Prove2me | Theorems.hex_99.hex_4e.Thm_Formalism_L2_SG_Pf_Carrier_CarPinTor_haar_measure_transport_invariant
-- name    : Formalism.L2.SG.Pf.Carrier.CarPinTor.haar_measure_transport_invariant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:14:50.155211+00:00
-- url     : https://prove2.me/theorems/994e47c5-99b4-55ab-8a47-a7dee6920cfd
-- title:
--   Car Pin Tor: haar measure transport invariant
-- statement:
--   The Car Pin Tor construction uses the haar measure transport invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/HaarMeasureTransportInvariant.lean#L63-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/HaarMeasureTransportInvariant.lean#L63-L127

import Mathlib
import Definitions.hex_aa.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_QuotTrHolds
import Definitions.hex_f6.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinCut
import Definitions.hex_e7.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_HaarMeasureTransportInvariant
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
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
open scoped ENNReal Pointwise
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.CarPinTor
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.LocWSOf Formalism.MainNotions.S
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {v : InfinitePlace X.B.I.F} {lam : ℂ}
  {Q : Matrix (Fin X.B.I.n) (Fin (2 * D.R.rS + D.R.k + 1)) ℂ} {Qi : Matrix (Fin (2 * D.R.rS + D.R.k + 1)) (Fin X.B.I.n) ℂ}
variable (hT : IsTranspC X v lam D.R.k D.R.rS Q Qi) (u u' : D.what₂.Word) (γ : Formalism.REAL.UJ (X.B.I.ε v))
  (μRv : Measure (Formalism.REAL.UJ (X.B.I.ε v)))
include hT

theorem Formalism.L2.SG.Pf.Carrier.CarPinTor.haar_measure_transport_invariant (hH : IsHaarLoc (StSet (Formalism.L2.SG.Pf.Carrier.JointQuot.NV X u v)
      (Formalism.L2.SG.Pf.Carrier.JointQuot.NV X u' v) γ) μRv) :
    (μRv.map (fun x => Matrix.of.symm (trG Q Qi x))) (Formalism.FourierDecayAlt.C6.Rset (trG Q Qi γ))ᶜ = 0 ∧
    (∀ a ∈ Formalism.FourierDecayAlt.C6.Rset (trG Q Qi γ),
      (μRv.map (fun x => Matrix.of.symm (trG Q Qi x))).map (Formalism.QuantumDeterminants.lmulM a) = μRv.map (fun x => Matrix.of.symm (trG Q Qi x))) ∧
    μRv.map (fun x => Matrix.of.symm (trG Q Qi x)) ≠ 0 := by sorry
