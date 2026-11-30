-- Prove2me | Theorems.hex_86.hex_96.Thm_GlobalTheory_VolHeckeCompare_volBox_eq
-- name    : GlobalTheory.VolHeckeCompare.volBox_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:19:12.669282+00:00
-- url     : https://prove2.me/theorems/86969462-cd5e-5500-bd51-af9a076da17f
-- title:
--   Vol Hecke Compare: vol Box eq
-- statement:
--   The Vol Hecke Compare construction uses the vol Box eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsFundamentalDomainOfHaar.lean#L454-L474
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsFundamentalDomainOfHaar.lean#L454-L474

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_0d.hex_2f.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_UnitaryVolumePairs
import Definitions.hex_42.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroupStatement
import Definitions.hex_26.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariantStatement
import Definitions.hex_e6.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsHyperbolicCompletionStatement
import Definitions.hex_8e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FinrankAddTwoMulOfHyperbolicPairsStatement
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticExtNormFormOverAlgebraStatement
import Definitions.hex_61.hex_35.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticFormIdeleValuesMemNhdsOneStatement
import Definitions.hex_02.hex_51.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIdeleNotMulNormStatement
import Definitions.hex_e1.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsInfEmbUnique
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.VolHeckeCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.VolHeckeCompare.volBox_eq {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D) {P Q : ℕ}
    (A : D.what₂.Tau → Matrix (Fin P ⊕ Fin Q) (Fin V.rank) ℂ) (B : D.what₂.Tau → Set (UpqT P Q)) :
    UnitaryVolumePairs.volBox θ V A B = {h : GA D V | (∀ y, y ∈ latHat D.host.F D.host.E (L0c D V) ↔
                       (finMat D.sp.cm.sig V.gram h).mulVec y ∈ latHat D.host.F D.host.E (L0c D V)) ∧
        ∀ ρ, ∃ b ∈ B ρ, UpqT.mat b * A ρ = A ρ * infMat D.sp.cm.sig V.gram (θ ρ) h} := by sorry
