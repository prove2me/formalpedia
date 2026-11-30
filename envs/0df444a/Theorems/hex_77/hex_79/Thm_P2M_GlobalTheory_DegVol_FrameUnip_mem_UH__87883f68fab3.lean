-- Prove2me | Theorems.hex_77.hex_79.Thm_P2M_GlobalTheory_DegVol_FrameUnip_mem_UH__87883f68fab3
-- name    : P2M_GlobalTheory_DegVol_FrameUnip_mem_UH__87883f68fab3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:10:19.34497+00:00
-- url     : https://prove2.me/theorems/7779fa45-5d78-5661-926d-c1e8986906eb
-- title:
--   P2 M Global Theory Deg Vol Frame Unip mem UH  87883f68fab3: P2 M Global Theory Deg Vol Frame Unip mem UH  87883f68fab3
-- statement:
--   The P2 M Global Theory Deg Vol Frame Unip mem UH  87883f68fab3 construction uses the P2 M Global Theory Deg Vol Frame Unip mem UH  87883f68fab3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealMatrixMemBesselUnipotentOfFrame.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealMatrixMemBesselUnipotentOfFrame.lean#L42-L52

import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_bf.hex_8b.Def_Formalism_FlagUnipotentLattices_MemOfOrthogonalAnisotropic
import Definitions.hex_46.hex_e5.Def_Formalism_FormalDegreeBessel_StatementG
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_d1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordOfMemXa
import Definitions.hex_15.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealMatrixMemBesselUnipotentOfFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism.HermitianLatticeCounting.S6 Formalism.QuantumDeterminants GlobalTheory.DegVol.RealMat
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.FrameUnip
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {k r : ℕ} {σ : K →+* ℂ} {Φ : V → Fin (2 * r + k + 1) → ℂ}

theorem P2M_GlobalTheory_DegVol_FrameUnip_mem_UH__87883f68fab3 (h : GlobalTheory.DegVol.IsReal H k r σ Φ) {m : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (e : ∀ x y, herm (Hpk k r) (m *ᵥ Φ x) (m *ᵥ Φ y) = herm (Hpk k r) (Φ x) (Φ y)) : m ∈ UH (Hpk k r) := by sorry

alias «GlobalTheory».«DegVol».«FrameUnip».«mem_UH'» := P2M_GlobalTheory_DegVol_FrameUnip_mem_UH__87883f68fab3
