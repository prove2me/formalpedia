-- Prove2me | Theorems.hex_5f.hex_2f.Thm_GlobalTheory_T_latticeProjection_baseChange_dvr_comm
-- name    : GlobalTheory.T.latticeProjection_baseChange_dvr_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:31:29.51103+00:00
-- url     : https://prove2.me/theorems/5f2fd2f3-3745-5783-8381-381e65bb8241
-- title:
--   T: lattice Projection base Change dvr comm
-- statement:
--   The T construction uses the lattice Projection base Change dvr comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeProjectionBaseChangeDvrCommStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeProjectionBaseChangeDvrCommStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeProjectionBaseChangeDvrComm
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_de.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeProjectionBaseChangeDvrCommStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2 NumberField IsDedekindDomain Module
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.latticeProjection_baseChange_dvr_comm : ∀ (K : Type) [Field K] [NumberField K] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (e : K →+* FractionRing O) (V V' : Type) [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [FiniteDimensional K V] [AddCommGroup V'] [Module (FractionRing O) V'] [Module O V'] [IsScalarTower O (FractionRing O) V'] (iV : V →ₛₗ[e] V') (ι : Type) (b : Basis ι K V), LinearIndependent (FractionRing O) (fun a => iV (b a)) → (∀ a : 𝓞 K, e (a : K) ∈ (algebraMap O (FractionRing O)).range) → ∀ (A : Submodule (𝓞 K) V) (U U' : Submodule K V), IsCompl U U' → Submodule.span O (iV '' ((U.restrictScalars (𝓞 K) ⊓ (A ⊔ U'.restrictScalars (𝓞 K)) : Submodule (𝓞 K) V) : Set V)) = (Submodule.span (FractionRing O) (iV '' (U : Set V))).restrictScalars O ⊓ (Submodule.span O (iV '' (A : Set V)) ⊔ (Submodule.span (FractionRing O) (iV '' (U' : Set V))).restrictScalars O) := by sorry
