-- Prove2me | Theorems.hex_7b.hex_05.Thm_Formalism_L2_SG_Pf_det_assoc_of_cok
-- name    : Formalism.L2.SG.Pf.det_assoc_of_cok
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:29:20.383027+00:00
-- url     : https://prove2.me/theorems/7b0548ec-55fe-5c42-a2b6-9525600e5eb2
-- title:
--   Pf: det assoc of cok
-- statement:
--   The Pf construction uses the det assoc of cok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportLoc.lean#L50-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportLoc.lean#L50-L117

import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Matrix NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators
variable {R : Type*} [CommRing R]

theorem Formalism.L2.SG.Pf.det_assoc_of_cok {n : Type*} [Fintype n] [DecidableEq n] (Z Z' : Matrix n n R)
    (φ : ((n → R) ⧸ LinearMap.range Z.mulVecLin) ≃ₗ[R] ((n → R) ⧸ LinearMap.range Z'.mulVecLin))
    (hZ : ∀ x, Z.det * x = 0 → x = 0) : ∃ u : Rˣ, Z'.det = Z.det * u := by sorry
