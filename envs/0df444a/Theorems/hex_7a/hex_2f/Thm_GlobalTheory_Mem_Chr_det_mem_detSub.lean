-- Prove2me | Theorems.hex_7a.hex_2f.Thm_GlobalTheory_Mem_Chr_det_mem_detSub
-- name    : GlobalTheory.Mem.Chr.det_mem_detSub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:43:43.393149+00:00
-- url     : https://prove2.me/theorems/7a2fc2b3-3867-562c-af19-193073590503
-- title:
--   Chr: det mem det Sub
-- statement:
--   The Chr construction uses the det mem det Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsRationalUnitaryDeterminantMapRationalUnitaryTo.lean#L197-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsRationalUnitaryDeterminantMapRationalUnitaryTo.lean#L197-L199

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.Mem.Chr.det_mem_detSub {N : ℕ} {M : Submodule (𝓞 L) (Fin N → L)} (x : Fin N → Fin N → L) (hx : ∀ i, x i ∈ M) :
    (Matrix.of x).det ∈ detSub M := by sorry
