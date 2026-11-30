-- Prove2me | Theorems.hex_a8.hex_7d.Thm_Formalism_L2_SG_Pf_det_scaled
-- name    : Formalism.L2.SG.Pf.det_scaled
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:47:16.14214+00:00
-- url     : https://prove2.me/theorems/a87db154-fc9a-4084-a3ab-30d64bd1f507
-- title:
--   Pf: det scaled
-- statement:
--   The Pf construction uses the det scaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportLoc.lean#L201-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportLoc.lean#L201-L211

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
variable {K S : Type} [Field K] [CommRing S]

theorem Formalism.L2.SG.Pf.det_scaled {n : ℕ} (ι : K →+* S) (ρ : Fin n → S) (κ : S) (P : Matrix (Fin n) (Fin n) K) :
    (Matrix.of fun x y => ρ x * ρ y * κ * ι (P x y)).det = (∏ x, ρ x) ^ 2 * κ ^ n * ι P.det := by sorry
