-- Prove2me | Theorems.hex_4a.hex_8c.Thm_GlobalTheory_MixedPlane_md_colF
-- name    : GlobalTheory.MixedPlane.md_colF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:49:24.54312+00:00
-- url     : https://prove2.me/theorems/4a8cb941-e852-50e0-bdae-95b8a766a9bb
-- title:
--   Mixed Plane: md col F
-- statement:
--   The Mixed Plane construction uses the md col F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneRestrictionPairReal.lean#L207-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneRestrictionPairReal.lean#L207-L217

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusMulVecX
import Definitions.hex_02.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionPairReal
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.MixedPlane
open Matrix
variable {R : Type} [CommRing R] {n m : ℕ}
variable {c : R →+* R} {J : Matrix (Fin n) (Fin n) R} {x y : Fin n → R} {ι : Matrix (Fin n) (Fin m) R}

theorem GlobalTheory.MixedPlane.md_colF (M : Matrix (Fin n) (Fin n) R) (t : R) (hMx : M *ᵥ x = t • x) (hMι : M * ι = ι)
    (k : Fin m ⊕ Fin 2) :
    fromBlocks M 0 0 1 *ᵥ colF x ι k = (Sum.elim 1 ![t, 1] k : R) • colF x ι k := by sorry
