-- Prove2me | Theorems.hex_57.hex_0d.Thm_GlobalTheory_WeilAdm_transport_adm
-- name    : GlobalTheory.WeilAdm.transport_adm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:02:52.590164+00:00
-- url     : https://prove2.me/theorems/570d571f-4714-59c5-857b-338bde2dcf9e
-- title:
--   Weil Adm: transport adm
-- statement:
--   The Weil Adm construction uses the transport adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransportedWeilDatumKeepsAdmissibleForms.lean#L90-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransportedWeilDatumKeepsAdmissibleForms.lean#L90-L113

import Mathlib
import Definitions.hex_5d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedSpaceVecPairAsAdeles
import Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryPartnerDiagStatement
import Definitions.hex_f2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumIsUnitaryAdelicSchwartzStatement
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicPureTensorFixedByOpenFiniteHeisenbergStatement
import Definitions.hex_5d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleLinearEquivMapsOpenFiniteSubgroupToOpenStatement
import Definitions.hex_57.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleLinearEquivRestrictsRealLinearEquivArchimedStatement
import Definitions.hex_68.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergFixedInvariantOpenCompactCompactSupporStatement
import Definitions.hex_81.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqFinsetSumPureTensorCosetIndicatorStatement
import Definitions.hex_8a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarAdelicVectorsBoundsPureTensorsSlicesStatement
import Definitions.hex_a4.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchSchwartzL2BoundedIntertwinerContinuousStatement
import Definitions.hex_c0.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumKeepsAdmissibleForms
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix ENNReal Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.WeilAdm

theorem GlobalTheory.WeilAdm.transport_adm : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) →
    ∀ (S T : HSp D) (χS χT : (AE D)ˣ →* Circle), IsHeckeChar D χS → IsHeckeChar D χT →
      ResEta D χS S.rank → ResEta D χT T.rank →
      ∀ (JA : Matrix (Fin T.rank) (Fin T.rank) D.host.E) (JB : Matrix (Fin S.rank) (Fin S.rank) D.host.E)
        (ξ : AF D.host.F ⊗[D.host.F] D.host.E), JA = T.gramᵀ →
        ξ • incM D.host.F JB = incM D.host.F (D.host.xi0 • S.gram⁻¹) →
        ∀ (κ : Type) [Fintype κ]
          (co : GlobalTheory.WeilM.Darboux (GlobalTheory.WeilM.symp (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.cA D.sp.cm.sig) ξ (incM D.host.F JA) (incM D.host.F JB)) κ),
          (∀ x : Matrix (Fin T.rank) (Fin S.rank) D.host.E, ∃ y z : κ → D.host.F,
            co.e (incM D.host.F x) = (fun i => algebraMap D.host.F (AF D.host.F) (y i), fun i => algebraMap D.host.F (AF D.host.F) (z i))) →
          ∀ ω : GA D S × GA D T →* Module.End ℂ (Formalism.IndefR.Datum.WO S T → ℂ),
            Formalism.IndefR.Datum.IsWeilDatumO ψ S T χS χT ω →
 ∀ om : GlobalTheory.WeilM.UG (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.cA D.sp.cm.sig) (incM D.host.F JA) ×
      GlobalTheory.WeilM.UG (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.cA D.sp.cm.sig) (incM D.host.F JB) →* Module.End ℂ ((κ → AF D.host.F) → ℂ),
                       GlobalTheory.WeilSchrodinger.IsTransport ψ co ω om →
                       ∀ p, ∀ l ∈ (GlobalTheory.WeilM.adeleClass D.host.F).adm κ, l ∘ₗ om p ∈ (GlobalTheory.WeilM.adeleClass D.host.F).adm κ := by sorry
