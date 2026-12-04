-- Prove2me | Theorems.hex_58.hex_53.Thm_Formalism_L2_SG_NGCut_NormalIntegrality_pair_int
-- name    : Formalism.L2.SG.NGCut.NormalIntegrality.pair_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:42:01.93893+00:00
-- url     : https://prove2.me/theorems/5853c894-e97c-5a1d-8b1f-7ffcbd70574e
-- title:
--   Normal Integrality: pair int
-- statement:
--   The Normal Integrality construction uses the pair int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NormalIntegrality.lean#L41-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NormalIntegrality.lean#L41-L85

import Mathlib
import Definitions.hex_d7.hex_7d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CardMulConjEqLeOfFractionalIdeal
import Definitions.hex_ee.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RelCOfOcc
import Definitions.hex_32.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepNormOneOfLeaves
import Definitions.hex_da.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NormalIntegrality
import Theorems.hex_d9.hex_d7.Thm_PI_SRW_pair_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E
variable (Λ : Submodule (𝓞 D.host.E) (VS D).V) (X : Submodule D.host.E (VS D).V) (y0 : (VS D).V)

theorem Formalism.L2.SG.NGCut.NormalIntegrality.pair_int (hun : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ)
    (hiso : ∀ x ∈ X, ∀ x' ∈ X, brS (VS D) x x' = 0) (horth : ∀ x ∈ X, brS (VS D) y0 x = 0)
    {l m : D.host.E} (hl : l ∈ Jsub Λ X y0) (hm : m ∈ Jsub Λ X y0) :
    ∃ c : 𝓞 D.host.E, (c : D.host.E) = brS (VS D) (l • y0) (m • y0) := by sorry
