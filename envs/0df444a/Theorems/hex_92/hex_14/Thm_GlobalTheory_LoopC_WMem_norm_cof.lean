-- Prove2me | Theorems.hex_92.hex_14.Thm_GlobalTheory_LoopC_WMem_norm_cof
-- name    : GlobalTheory.LoopC.WMem.norm_cof
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:40:07.453271+00:00
-- url     : https://prove2.me/theorems/9214d7b3-604b-5749-852c-a3d442d3e1a5
-- title:
--   WMem: norm cof
-- statement:
--   The WMem construction uses the norm cof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedFramesPerpendicularVectors.lean#L138-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedFramesPerpendicularVectors.lean#L138-L165

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_98.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsExtra
import Definitions.hex_0e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFramesPerpendicularVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.WMem

theorem GlobalTheory.LoopC.WMem.norm_cof {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}
    {r : ℕ} {T T' : E} (F : FlagG S r T) (F' : FlagG S r T') (hT : T ≠ 0) (x w : S.V) (ζ : E)
    (hx : x ∈ F.X) (hw : ∀ a, S.hT (F.fvec a) w = 0)
    (hom : ∑ b, Formalism.HermitianLatticeCounting.LatticeSumBounds.cofVec ((Zhat F F').submatrix Fin.castSucc id) b • F'.fvec b
      = x + w + ζ • F.z) :
    T * S.hT w w = leadMinorE (Zhat F F') (r + 1) * star (leadMinorE (Zhat F F') (r + 1)) -
      T * T' * (leadMinorE (Zhat F F') r * star (leadMinorE (Zhat F F') r)) := by sorry
