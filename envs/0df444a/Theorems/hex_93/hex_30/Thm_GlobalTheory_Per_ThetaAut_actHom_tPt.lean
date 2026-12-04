-- Prove2me | Theorems.hex_93.hex_30.Thm_GlobalTheory_Per_ThetaAut_actHom_tPt
-- name    : GlobalTheory.Per.ThetaAut.actHom_tPt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:06:29.892488+00:00
-- url     : https://prove2.me/theorems/9330cc72-9fb3-5eb1-9670-5672fb7c1602
-- title:
--   Theta Aut: act Hom t Pt
-- statement:
--   The Theta Aut construction uses the act Hom t Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ThetaKernelInvariance.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ThetaKernelInvariance.lean#L17-L26

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_b4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenKer
import Definitions.hex_14.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentConjugationStatement
import Definitions.hex_11.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentActionCocycleStatement
import Definitions.hex_64.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaKernelInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.ThetaAut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.Per.ThetaAut.actHom_tPt {L A : HSp D} (hr : L.rank ≤ A.rank) (c : D.host.E) (γ : GA D A) (a : Fin A.rank → AE D) :
    actHom L A 1 γ (tPt L A c a) = tPt L A c ((Formalism.L2.Theta.mt A γ).mulVec a) := by sorry
