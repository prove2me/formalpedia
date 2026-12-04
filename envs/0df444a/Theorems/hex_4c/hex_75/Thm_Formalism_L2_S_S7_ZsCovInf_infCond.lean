-- Prove2me | Theorems.hex_4c.hex_75.Thm_Formalism_L2_S_S7_ZsCovInf_infCond
-- name    : Formalism.L2.S.S7.ZsCovInf.infCond
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:02:15.691562+00:00
-- url     : https://prove2.me/theorems/4c75e535-4329-5817-ac6b-2e86e6f8e57e
-- title:
--   Zs Cov Inf: inf Cond
-- statement:
--   The Zs Cov Inf construction uses the inf Cond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirVolumeRatios/VolumeClassRepresentatives/ZsCovInf.lean#L96-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirVolumeRatios/VolumeClassRepresentatives/ZsCovInf.lean#L96-L153

import Definitions.hex_36.hex_24.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasLev
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_19.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovInf
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.ZsCovInf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (fr : Formalism.IndefR.Eqv.UI.Frames D V) {P Q : ℕ}

theorem Formalism.L2.S.S7.ZsCovInf.infCond (v : InfinitePlace D.host.F) {A : Matrix (Fin P ⊕ Fin Q) (Fin V.rank) ℂ}
    (hA : Aᴴ * Formalism.UG.Jpq P Q * A = V.gram.map (embOf D ((Formalism.L2.Host.tauPl D).symm v)))
    (e : Fin P ⊕ Fin Q ≃ Fin V.rank) (h1 : ∀ i, fr.ε v (e (Sum.inl i)) = true)
    (h2 : ∀ j, fr.ε v (e (Sum.inr j)) = false) (x : (Formalism.IndefR.Eqv.UI.instV fr).GA) (B : Set (UpqT P Q)) :
    (∃ b ∈ B, UpqT.mat b * A = A * infMat D.sp.cm.sig V.gram
        (Formalism.IndefR.Eqv.thetaC D ((Formalism.L2.Host.tauPl D).symm v)) (Formalism.IndefR.Eqv.UI.brg fr x)) ↔
      (x.1 v : Formalism.REAL.UJ (fr.ε v)) ∈ (fun g : Formalism.REAL.UJ (fr.ε v) => cEl fr v hA e h1 h2 * g * (cEl fr v hA e h1 h2)⁻¹) ⁻¹'
        (PI.UnitaryGroupMassFormula.CdHaarScale.Main.phi e h1 h2 '' B) := by sorry
