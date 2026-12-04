-- Prove2me | Theorems.hex_96.hex_ae.Thm_P2M_GlobalTheory_StdLatImg_cj_mem__91cfb98ce1ef
-- name    : P2M_GlobalTheory_StdLatImg_cj_mem__91cfb98ce1ef
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:08.208728+00:00
-- url     : https://prove2.me/theorems/96ae019c-63e2-5f36-b816-70de96606ea0
-- title:
--   P2 M Global Theory Std Lat Img cj mem  91cfb98ce1ef: P2 M Global Theory Std Lat Img cj mem  91cfb98ce1ef
-- statement:
--   The P2 M Global Theory Std Lat Img cj mem  91cfb98ce1ef construction uses the P2 M Global Theory Std Lat Img cj mem  91cfb98ce1ef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryImageStandardLatticeEqSelfDualLattice.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryImageStandardLatticeEqSelfDualLattice.lean#L21-L21

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_e4.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesTransportInnerLattices
import Definitions.hex_72.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryImageStandardLatticeEqSelfDualLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.StdLatImg
open GlobalTheory.HL.CoordInnerSnd
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}

theorem P2M_GlobalTheory_StdLatImg_cj_mem__91cfb98ce1ef {x : E} (hx : x ∈ M.L.O) : M.L.cj x ∈ M.L.O := by sorry

alias «GlobalTheory».«StdLatImg».«cj_mem'» := P2M_GlobalTheory_StdLatImg_cj_mem__91cfb98ce1ef
