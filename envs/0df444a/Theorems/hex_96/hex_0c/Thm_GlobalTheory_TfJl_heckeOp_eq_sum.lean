-- Prove2me | Theorems.hex_96.hex_0c.Thm_GlobalTheory_TfJl_heckeOp_eq_sum
-- name    : GlobalTheory.TfJl.heckeOp_eq_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T01:21:19.412911+00:00
-- url     : https://prove2.me/theorems/960caef8-3ac8-5efb-ae12-86ae70e720a2
-- title:
--   Tf Jl: hecke Op eq sum
-- statement:
--   The Tf Jl construction uses the hecke Op eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HolCuspLevDeltaNeBot.lean#L114-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HolCuspLevDeltaNeBot.lean#L114-L124

import Mathlib
import Definitions.hex_10.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TransferToDefiniteQuaternion
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HoloOcc
import Definitions.hex_72.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FoundBridge
import Definitions.hex_2d.hex_fe.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IwahoriDoubleCosets
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_f8.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsHoloDelta
import Definitions.hex_e9.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HolCuspLevDeltaNeBot
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep UpperTheory.V.Af UpperTheory.V UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open scoped Matrix
open GlobalTheory GlobalTheory.TfJl
variable {G : Type} [Group G]
variable {U : Subgroup G} {M : Type} [AddCommGroup M] [Module ℂ M]

theorem GlobalTheory.TfJl.heckeOp_eq_sum (ρ : Representation ℂ G M) (f : HeckeFn U) {m : M} (hm : m ∈ Hi.fixd ρ U) {ι : Type} (s : Finset ι) (x : ι → G)
    (hinj : Set.InjOn (fun i => (x i : G ⧸ U)) s) (hcov : ∀ g, f.toFun g ≠ 0 → ∃ i ∈ s, (x i : G ⧸ U) = g) :
    heckeOp ρ f m = ∑ i ∈ s, f.toFun (x i) • ρ (x i) m := by sorry
