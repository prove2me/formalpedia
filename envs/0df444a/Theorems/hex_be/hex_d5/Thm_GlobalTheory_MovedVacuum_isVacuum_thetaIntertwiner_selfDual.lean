-- Prove2me | Theorems.hex_be.hex_d5.Thm_GlobalTheory_MovedVacuum_isVacuum_thetaIntertwiner_selfDual
-- name    : GlobalTheory.MovedVacuum.isVacuum_thetaIntertwiner_selfDual
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:20:54.695981+00:00
-- url     : https://prove2.me/theorems/bed541a5-9444-54ae-93af-1165bbc6cd70
-- title:
--   Moved Vacuum: is Vacuum theta Intertwiner self Dual
-- statement:
--   The Moved Vacuum construction uses the is Vacuum theta Intertwiner self Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsVacuumMovedThetaVacuum.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsVacuumMovedThetaVacuum.lean#L13-L27

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_f2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeTransportPreservesSelfDual
import Definitions.hex_b1.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntertwinerSelfDualVacuumIsVacuum
import Definitions.hex_06.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleCharactersExist
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_fd.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVacuumMovedThetaVacuum
import Theorems.hex_fe.hex_ab.Thm_GlobalTheory_VacuumMove_isVacuum_thetaIntertwiner_selfDual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
open GlobalTheory GlobalTheory.MovedVacuum

theorem GlobalTheory.MovedVacuum.isVacuum_thetaIntertwiner_selfDual (D : D7) (cc : Ideal (𝓞 D.host.K)) (dl t0 : ℂ) (hc : StandardLatticesGL3.Crv D cc dl)
    (ht : GL3Theta.IsTwoTorsionPointUnkilled D (TaylorLogMetric.lamOf D cc dl) t0) {a b : ℕ}
    {L L₁ : Submodule (𝓞 D.host.E) (Fin a → D.host.E)} {L' L₁' : Submodule (𝓞 D.host.E) (Fin b → D.host.E)}
    (hL : StandardLatticesGL3.SD D L) (hL' : StandardLatticesGL3.SD D L') (hL₁ : StandardLatticesGL3.SD D L₁) (hL₁' : StandardLatticesGL3.SD D L₁')
    {G : TaylorLogMetric.VC D a b → ℂ} (hG : StandardLatticesGL3.ThetaVectorUpToUnits D (TaylorLogMetric.tor0 D cc dl) t0 L L' G) :
    StandardLatticesGL3.ThetaVectorUpToUnits D (TaylorLogMetric.tor0 D cc dl) t0 L₁ L₁'
      (TaylorLogMetric.Iop D (TaylorLogMetric.tor0 D cc dl) (TaylorLogMetric.La D (TaylorLogMetric.tor0 D cc dl) L L')
        (TaylorLogMetric.La D (TaylorLogMetric.tor0 D cc dl) L₁ L₁') G) := by sorry
