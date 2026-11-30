-- Prove2me | Theorems.hex_92.hex_e0.Thm_P2M_GlobalTheory_DegVol_FrameUnip_phi_sum__929770c3d1e8
-- name    : P2M_GlobalTheory_DegVol_FrameUnip_phi_sum__929770c3d1e8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:10:07.180292+00:00
-- url     : https://prove2.me/theorems/92e0be83-5792-5dad-a5f6-d0cdf5029aec
-- title:
--   P2 M Global Theory Deg Vol Frame Unip phi sum  929770c3d1e8: P2 M Global Theory Deg Vol Frame Unip phi sum  929770c3d1e8
-- statement:
--   The P2 M Global Theory Deg Vol Frame Unip phi sum  929770c3d1e8 construction uses the P2 M Global Theory Deg Vol Frame Unip phi sum  929770c3d1e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealMatrixMemBesselUnipotentOfFrame.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealMatrixMemBesselUnipotentOfFrame.lean#L26-L31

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

theorem P2M_GlobalTheory_DegVol_FrameUnip_phi_sum__929770c3d1e8 (h : GlobalTheory.DegVol.IsReal H k r σ Φ) {α : Type} (s : Finset α) (f : α → V) :
    Φ (∑ i ∈ s, f i) = ∑ i ∈ s, Φ (f i) := by sorry

alias «GlobalTheory».«DegVol».«FrameUnip».«phi_sum'» := P2M_GlobalTheory_DegVol_FrameUnip_phi_sum__929770c3d1e8
