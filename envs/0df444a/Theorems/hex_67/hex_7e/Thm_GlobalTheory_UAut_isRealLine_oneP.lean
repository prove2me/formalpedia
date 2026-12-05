-- Prove2me | Theorems.hex_67.hex_7e.Thm_GlobalTheory_UAut_isRealLine_oneP
-- name    : GlobalTheory.UAut.isRealLine_oneP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:16:47.849746+00:00
-- url     : https://prove2.me/theorems/677ebba1-27d5-5e79-ae73-796a567bee35
-- title:
--   UAut: is Real Line one P
-- statement:
--   The UAut construction uses the is Real Line one P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieOneParameterIsRealOneParamSubgroupAdel.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieOneParameterIsRealOneParamSubgroupAdel.lean#L11-L18

import Mathlib
import Definitions.hex_ff.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportWordMul
import Definitions.hex_41.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieOneParameterIsRealOneParamSubgroupAdel
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th GlobalTheory.UAut
open Matrix GlobalTheory.AdelicU
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UAut

theorem GlobalTheory.UAut.isRealLine_oneP (D : D7) (θ : InfF D) (hθ : IsInfFam θ) (V : HSp D) (τ : D.what₂.Tau)
    (X : Matrix (Fin V.rank) (Fin V.rank) ℂ) (hX : X ∈ lieAt V τ) :
    GlobalTheory.SiegelSet.IsRealLine D.sp.cm.sig V.gram (oneP θ V τ X) := by sorry
