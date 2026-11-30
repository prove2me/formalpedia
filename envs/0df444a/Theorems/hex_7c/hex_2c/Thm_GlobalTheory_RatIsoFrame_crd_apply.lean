-- Prove2me | Theorems.hex_7c.hex_2c.Thm_GlobalTheory_RatIsoFrame_crd_apply
-- name    : GlobalTheory.RatIsoFrame.crd_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T06:16:50.142779+00:00
-- url     : https://prove2.me/theorems/7c2cd341-9cb6-43fc-ae19-a52cf87f9a41
-- title:
--   Rat Iso Frame: crd apply
-- statement:
--   The Rat Iso Frame construction uses the crd apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsometryHermFrameUnipotent.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsometryHermFrameUnipotent.lean#L24-L27

import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_bf.hex_8b.Def_Formalism_FlagUnipotentLattices_MemOfOrthogonalAnisotropic
import Definitions.hex_46.hex_e5.Def_Formalism_FormalDegreeBessel_StatementG
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7b.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryHermFrameUnipotent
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
open scoped BigOperators
open GlobalTheory GlobalTheory.RatIsoFrame
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  (H : Formalism.HermitianLatticeCounting.S6.HermSpace K V) {r : ℕ}

theorem GlobalTheory.RatIsoFrame.crd_apply (e f : Fin r → V) (z : V) (g h : Fin r → V) (t v : V) :
    crd H e f z g h t v = ∑ a, H.B v (f a) • g a + ∑ a, H.B v (e a) • h a +
      ((H.B z z)⁻¹ * H.B v z) • t := by sorry
