-- Prove2me | Theorems.hex_c4.hex_44.Thm_GlobalTheory_LoopC_Partner_det_seen_le
-- name    : GlobalTheory.LoopC.Partner.det_seen_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:54:16.458164+00:00
-- url     : https://prove2.me/theorems/c444078a-a15f-5cd8-b9d9-5f7d72e53b51
-- title:
--   Partner: det seen le
-- statement:
--   The Partner construction uses the det seen le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsPartnerLift.lean#L403-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsPartnerLift.lean#L403-L454

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSq
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_b6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeOfSpan
import Definitions.hex_a5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPartnerLift
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.Partner
open Formalism.MainNotions.S.Cnt GlobalTheory.Mass
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Λ : LatV D}

theorem GlobalTheory.LoopC.Partner.det_seen_le {T : D.host.E} (F : Fg D T) (hΛ : Submodule.IsLattice D.host.E Λ)
    (hu : Formalism.HermitianLatticesTheory.IsUnimodular (hS D).hT Λ) (hW : WHyp D F (Wsp D)) (hp : IsPosDef (D.sp.X 0).hT)
    (hL0 : IsIntLat (D.sp.X 0).hT (L0X D Λ F)) (M : LatV D) (hM : M ≤ Λ) (hX : Xplus F ≤ spanE (hS D) M)
    (hn : spanE (hS D) M ⊓ orth (hS D) (spanE (hS D) M) = ⊥) :
    detW D (seen D F (Λ ⊓ toO (hS D) (orth (hS D) (spanE (hS D) M)))) ≤ latDet (hS D) M := by sorry
