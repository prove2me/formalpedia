-- Prove2me | Theorems.hex_63.hex_7a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_induced_of_slice
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.induced_of_slice
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:56:13.447156+00:00
-- url     : https://prove2.me/theorems/637a498e-ce0a-51fd-8eba-55f0d6d66ab0
-- title:
--   S0: induced of slice
-- statement:
--   The S0 construction uses the induced of slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/SlopeRamifiedInducedPrimeField.lean#L149-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/SlopeRamifiedInducedPrimeField.lean#L149-L267

import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_59.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_GroupActionMulSingleEqDilation
import Definitions.hex_e9.hex_ef.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_SlopeRamifiedInducedPrimeField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col NumberField Module
variable {K : Type} [Field K] [NumberField K] [StarRing K]
  {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)]
  [∀ i, DecidableEq (G i)]
variable [IsTotallyComplex K]

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.induced_of_slice (B : HLat K) (hB : B.Good) (hB0 : B.L ≠ ⊥)
    (ρ : (∀ i, G i) →* Module.End K B.V) (W : Submodule K B.V)
    (hbij : Function.Bijective (t2sPsi B ρ W))
    (horth : ∀ v g h (x y : W), majAt B.b B.X v (ρ g (x : B.V)) (ρ h (y : B.V)) =
      if g = h then majAt B.b B.X v (x : B.V) (y : B.V) else 0)
    (hLc : ∀ F : (∀ i, G i) → W, t2sPsi B ρ W F ∈ B.L ↔ ∀ g, (F g : B.V) ∈ B.L) :
    ∃ Wh : HLat K, Wh.Good ∧ Wh.L ≠ ⊥ ∧
      ∃ Ψ : ((∀ i, G i) → Wh.V) →ₗ[K] B.V, Function.Injective Ψ ∧
        (∀ v F F', majAt B.b B.X v (Ψ F) (Ψ F') = ∑ a, majAt Wh.b Wh.X v (F a) (F' a)) ∧
        B.L = (T2.piL (∀ i, G i) Wh.L).map (Ψ.restrictScalars (𝓞 K)) ∧
        (⨅ i, LinearMap.ker (t2sNm B ρ i)) = (RamFun.ramFun K G Wh.V).map Ψ := by sorry
