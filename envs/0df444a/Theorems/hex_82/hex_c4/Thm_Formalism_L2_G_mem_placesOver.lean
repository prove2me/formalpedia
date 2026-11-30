-- Prove2me | Theorems.hex_82.hex_c4.Thm_Formalism_L2_G_mem_placesOver
-- name    : Formalism.L2.G.mem_placesOver
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T01:41:14.901793+00:00
-- url     : https://prove2.me/theorems/82c413e0-b269-412d-861d-6a4a0a85af6d
-- title:
--   G: mem places Over
-- statement:
--   The G construction uses the mem places Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/AtGGlob.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/AtGGlob.lean#L28-L31

import Definitions.hex_16.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SignBlockDeterminant
import Definitions.hex_04.hex_06.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_AtGGlob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable (F : Type) [Field F] [NumberField F]

theorem Formalism.L2.G.mem_placesOver (g : ℕ) (hg : g ≠ 0) (v : HeightOneSpectrum (𝓞 F)) :
    v ∈ placesOver F g ↔ ((g : ℕ) : 𝓞 F) ∈ v.asIdeal := by sorry
