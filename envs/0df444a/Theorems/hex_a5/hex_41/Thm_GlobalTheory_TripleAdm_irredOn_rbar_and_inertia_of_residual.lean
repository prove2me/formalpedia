-- Prove2me | Theorems.hex_a5.hex_41.Thm_GlobalTheory_TripleAdm_irredOn_rbar_and_inertia_of_residual
-- name    : GlobalTheory.TripleAdm.irredOn_rbar_and_inertia_of_residual
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T16:32:36.338653+00:00
-- url     : https://prove2.me/theorems/a5410d92-511c-58c4-911a-4df830e0f7ea
-- title:
--   Triple Adm: irred On rbar and inertia of residual
-- statement:
--   The Triple Adm construction uses the irred On rbar and inertia of residual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/SGalRead.lean#L199-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/SGalRead.lean#L199-L246

import Definitions.hex_19.hex_97.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_GalRead
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_7a.hex_57.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_IsTripleAtOfConj
import Definitions.hex_67.hex_7b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ExistsReading
import Definitions.hex_af.hex_4e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ResTiedOfPlSide
import Definitions.hex_6b.hex_7f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ExistsGalRepCast
import Definitions.hex_18.hex_d0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CharpolyCConjRed
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_Triple
import Definitions.hex_e3.hex_22.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_IsPotCrysAtOfMono0
import Definitions.hex_eb.hex_7f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SGalRead
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_b1.hex_98.Thm_GlobalTheory_LocalData_resChar_prime
import Theorems.hex_3a.hex_7a.Thm_GlobalTheory_PartDims_places
import Theorems.hex_9a.hex_e1.Thm_GlobalTheory_TopStep_CongQ_red
import Theorems.hex_5e.hex_38.Thm_GlobalTheory_Triple_Reading_Induces_resChar
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.TripleAdm
open NumberField IsDedekindDomain Polynomial Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open Formalism.CyclotomicNorms (Fbar rootsBar IsGood IrredOn BB primeToPart)
open GlobalTheory.TameLabels GlobalTheory.TripleResidual
open GlobalTheory.TypeLeaf (WildOne FrobDense)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf IsReduction Zbar GalE toFb)
open GlobalTheory.Triple (IsParam IsResidual Reading IsChars IsTripleWith IsTripleFor IsTripleOf IsTriple muBase hframe jIdx)
open GlobalTheory.TwistDet GlobalTheory.GalChar Formalism.L2.Host
variable {D : D7}
variable {σ : D.what₂.FT} {π : D.naut.CG D.R.r} {w : D.what₂.places.Pl}

theorem GlobalTheory.TripleAdm.irredOn_rbar_and_inertia_of_residual (Y : NTw D.R D.host D.what₂ D.LL0 D.nd) (hW : WildOne D) (hg : D.nd.goodRow σ) (hπ : IsParam σ π)
    {l : ℕ} [Fact l.Prime] (hl : D.what₂.places.resChar w = l) {ι : Qbar l ≃+* ℂ}
    {r : GalE D →* GL (Fin D.R.r) (Qbar l)} {red : Zbar l →+* FbAt D w} (hr : _root_.UpperTheory.GalS.IsGaloisRepOfN D π l ι r)
    (hρ : IsResidual ι r σ w red) :
    @IrredOn _ _ ⟨D.what₂.places.resChar_prime w⟩ _ _ (D.ntypes.rbar σ w) ⊤ ∧
    ∀ k, l ≠ D.host.g k → ∀ v : D.nd.PlG k,
      (∀ s ∈ Ine (F := D.host.E) (D.nd.plOm.1 (D.naut.plGw k v)),
        ((D.ntypes.rbar σ w (cConj Y s) : GL _ _) : Matrix (Fin D.R.r) (Fin D.R.r) (FbAt D w)).charpoly =
          ((D.ntypes.rbar σ w s⁻¹ : GL _ _) : Matrix (Fin D.R.r) (Fin D.R.r) (FbAt D w)).charpoly) ∧
      (∀ u, WildAt (D.nd.plOm.1 (D.naut.plGw k v)) u → D.ntypes.rbar σ w u = 1) ∧
      ∀ (j : Fin D.R.m) (u : (ZMod (D.host.g k))ˣ), u = D.nd.chiT k v j ∨ u = (D.nd.chiT k v j)⁻¹ →
        ¬ ((D.ntypes.rbar σ w (D.ntypes.tg k v) : GL _ _) : Matrix (Fin D.R.r) (Fin D.R.r) (FbAt D w)).charpoly.IsRoot
          (D.ntypes.iota k v w (toFb D k u)) := by sorry
