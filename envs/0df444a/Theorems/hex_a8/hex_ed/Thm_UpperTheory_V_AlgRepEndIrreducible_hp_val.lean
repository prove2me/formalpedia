-- Prove2me | Theorems.hex_a8.hex_ed.Thm_UpperTheory_V_AlgRepEndIrreducible_hp_val
-- name    : UpperTheory.V.AlgRepEndIrreducible.hp_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:09:34.592753+00:00
-- url     : https://prove2.me/theorems/a8ed0967-95c9-5c5a-a55a-d88bf2eccef3
-- title:
--   Alg Rep End Irreducible: hp val
-- statement:
--   The Alg Rep End Irreducible construction uses the hp val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WignerHighestWeights/IsAlgIsoRefl.lean#L115-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WignerHighestWeights/IsAlgIsoRefl.lean#L115-L115

import Mathlib
import Definitions.hex_b9.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_AlgInfCharIff
import Definitions.hex_b4.hex_8e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__WignerVanishingGL_a065ac49061e0780
import Definitions.hex_b7.hex_e2.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_AntisymmetrizedProductEqFactorialSmulQdet
import Definitions.hex_5d.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_IsAlgIsoRefl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh
open UpperTheory UpperTheory.V UpperTheory.V.AlgRepEndIrreducible
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
omit [NumberField E]

theorem UpperTheory.V.AlgRepEndIrreducible.hp_val (X : Matrix (Fin a) (Fin a) (Cinf E)) : (hp (toL X)).1 = (1 / 2 : ℝ) • (X + star X) := by sorry
