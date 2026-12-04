-- Prove2me | Theorems.hex_61.hex_37.Thm_GlobalTheory_WeilDeligne_TwistAway_isFrobSS_tensor_line
-- name    : GlobalTheory.WeilDeligne.TwistAway.isFrobSS_tensor_line
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:42:38.172695+00:00
-- url     : https://prove2.me/theorems/6137f34b-a840-5a9f-ac0f-68e67db3d31e
-- title:
--   Twist Away: is Frob SS tensor line
-- statement:
--   The Twist Away construction uses the is Frob SS tensor line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WeilDeligneParamOfLadicRepTwistDetAwayFromL.lean#L64-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WeilDeligneParamOfLadicRepTwistDetAwayFromL.lean#L64-L84

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_b8.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamOfLadicRepTwistDetAwayFromL
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.WeilDeligne
open GlobalTheory.WeilDeligne.TwistAway
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
  {l : ℕ} [Fact l.Prime] {a : ℕ}
variable {t : Ine (F := E) A →* Multiplicative ℤ_[l]}

theorem GlobalTheory.WeilDeligne.TwistAway.isFrobSS_tensor_line {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Weil h → Module.End ℂ V} {N : Module.End ℂ V} {a₀ : WDRep h V}
    {ψ : Weil h → Module.End ℂ (Fin 1 → ℂ)} {b₀ : WDRep h (Fin 1 → ℂ)}
    (ha : IsFrobSS ρ N a₀) (hb : IsFrobSS ψ 0 b₀) :
    IsFrobSS (fun g => TensorProduct.map (ρ g) (ψ g)) (N.rTensor (Fin 1 → ℂ)) (a₀.tensor b₀) := by sorry
