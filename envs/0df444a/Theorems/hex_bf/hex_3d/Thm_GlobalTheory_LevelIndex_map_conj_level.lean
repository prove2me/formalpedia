-- Prove2me | Theorems.hex_bf.hex_3d.Thm_GlobalTheory_LevelIndex_map_conj_level
-- name    : GlobalTheory.LevelIndex.map_conj_level
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:34:00.920701+00:00
-- url     : https://prove2.me/theorems/bf3da02c-22e6-543f-bda1-46727d249341
-- title:
--   Level Index: map conj level
-- statement:
--   The Level Index construction uses the map conj level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LocalLevelRelIndexAtLevelPrimeSelfDual.lean#L100-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LocalLevelRelIndexAtLevelPrimeSelfDual.lean#L100-L118

import Mathlib
import Definitions.hex_4c.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualStabiliserIndex
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_93.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuedAlgebraMapLtOneIff
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_f8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsFrameCm
import Definitions.hex_6d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexConjLevelVL
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_04.hex_93.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RingEquivAdicCompletionMemIntegersIff
import Definitions.hex_5d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemIntVIffOfSplitting
import Definitions.hex_ca.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitStabGLIffMemRange
import Definitions.hex_f3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexCongPre
import Definitions.hex_ec.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsUnitriGlEquiv
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabilizerIndex
import Definitions.hex_e8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMemProjEqOnFinset
import Definitions.hex_03.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalLevelRelIndexAtLevelPrimeSelfDual
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelIndex
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.LevelIndex.map_conj_level {S : Subring A} {τ : A →+* A} {J : Matrix n n A} {Λ Λ' : Submodule S (n → A)}
    {γ : GL n A} (hγ : γ ∈ UJ τ J) (h : ∀ x, x ∈ Λ ↔ γ.1 *ᵥ x ∈ Λ') :
    (level τ J Λ).map (MulAut.conj γ).toMonoidHom = level τ J Λ' := by sorry
