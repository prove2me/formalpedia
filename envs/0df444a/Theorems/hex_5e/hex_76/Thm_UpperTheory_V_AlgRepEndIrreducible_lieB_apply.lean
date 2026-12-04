-- Prove2me | Theorems.hex_5e.hex_76.Thm_UpperTheory_V_AlgRepEndIrreducible_lieB_apply
-- name    : UpperTheory.V.AlgRepEndIrreducible.lieB_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:03:08.338439+00:00
-- url     : https://prove2.me/theorems/5e768bda-67ed-56af-8738-c16c0a0267b2
-- title:
--   Alg Rep End Irreducible: lie B apply
-- statement:
--   The Alg Rep End Irreducible construction uses the lie B apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WignerHighestWeights/IsAlgIsoRefl.lean#L175-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WignerHighestWeights/IsAlgIsoRefl.lean#L175-L176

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
open scoped TensorProduct
variable [IsTotallyComplex E]

theorem UpperTheory.V.AlgRepEndIrreducible.lieB_apply (π : CuspSub E a) (Ξ : AlgRep E a) (X : Lie E a) :
    lieB π Ξ X = (Matrix.toLin' (Ξ.dmat X)).lTensor _ := by sorry
